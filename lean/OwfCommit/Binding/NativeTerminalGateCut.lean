import OwfCommit.Binding.NativeTerminalReflection

/-! Disintegrate the physical fine terminal read on the stopped recorder
prefix. At each positive prefix, the recorded gates determine the conditional
history read. Only the chronological copy and prefix marginal is supplied. -/
namespace OwfCommit.NativeTerminalGateCut

open ClassicalInteraction CompilerTarget HonestOpening Matrix NativeRecordingTree
open NativeTerminalReflection NativeTerminalTrial RecorderArgument RecorderInstrument TwoPhaseCommitment
open scoped Classical ComplexOrder ENNReal

noncomputable section

variable {M : Machines} {W : ℕ} [NeZero W] (E : Execution M)

abbrev Witness (M : Machines) := Option (Fin M.witnesses)

private def outcomeEquiv : Stop M W × Witness M ≃ Outcome M W where
  toFun v := outcome v.1 v.2
  invFun v := ((v.1,v.2.1,⟨v.2.2.1,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2.1⟩), v.2.2.2.2.2.2)
  left_inv := by rintro ⟨⟨t,c,ω,j,h,e⟩,x⟩; rfl
  right_inv := by rintro ⟨t,c,ω,j,h,e,x⟩; rfl

/-- The real mass of a chronological stop, before the fine measurement. -/
def stoppedWeight (a : Stop M W) : ℝ := (stopped E a).trace.re / M.T

private theorem stopped_trace_nonneg (a : Stop M W) : 0 ≤ (stopped E a).trace.re :=
  (Complex.nonneg_iff.mp (stopped_pos E a).trace_nonneg).1

private theorem stoppedWeight_nonneg (a : Stop M W) : 0 ≤ stoppedWeight E a :=
  div_nonneg (stopped_trace_nonneg E a) (Nat.cast_nonneg _)

private theorem stoppedWeight_total : (∑ a : Stop M W, stoppedWeight E a) = 1 := by
  calc
    _ = ∑ a : Stop M W, ∑ x, weight E (outcome a x) :=
      Finset.sum_congr rfl fun a _ => (stopped_marginal E a).symm
    _ = ∑ b : Stop M W × Witness M, weight E (outcomeEquiv b) :=
      (Fintype.sum_prod_type (fun b : Stop M W × Witness M => weight E (outcomeEquiv b))).symm
    _ = ∑ v : Outcome M W, weight E v := outcomeEquiv.sum_comp _
    _ = 1 := weight_total E

/-- The normalized prior of the actual stopped instrument. -/
def stoppedLaw : PMF (Stop M W) :=
  PMF.ofFintype (fun a => ENNReal.ofReal (stoppedWeight E a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => stoppedWeight_nonneg E a),
      stoppedWeight_total, ENNReal.ofReal_one])

/-- The physical fine law after a positive stop, with a default on a
zero-probability branch. -/
def fineGiven (a : Stop M W) : PMF (Witness M) :=
  if live : 0 < (stopped E a).trace.re then conditionedFineLaw E a live else PMF.pure none

private theorem stoppedFine_atom (a : Stop M W) (x : Witness M) :
    terminalLaw E (outcome a x) = stoppedLaw (W := W) E a * fineGiven E a x := by
  by_cases live : 0 < (stopped E a).trace.re
  · rw [terminalLaw, stoppedLaw, PMF.ofFintype_apply, PMF.ofFintype_apply, fineGiven, dite_eq_left live,
      conditionedFineLaw_weight E a live]
    change ENNReal.ofReal (stoppedWeight E a * ((conditionedFineLaw E a live) x).toReal) = _
    rw [ENNReal.ofReal_mul (stoppedWeight_nonneg E a),
      ENNReal.ofReal_toReal ((conditionedFineLaw E a live).apply_ne_top x)]
  · have zero : (stopped E a).trace.re = 0 :=
      le_antisymm (le_of_not_gt live) (stopped_trace_nonneg E a)
    have weightZero : weight E (outcome a x) = 0 := by
      apply le_antisymm _ (weight_nonneg E _)
      calc
        _ ≤ ∑ y, weight E (outcome a y) :=
          Finset.single_le_sum (fun y _ => weight_nonneg E _) (Finset.mem_univ x)
        _ = 0 := by rw [stopped_marginal, zero, zero_div]
    simp [terminalLaw, stoppedLaw, stoppedWeight, zero, weightZero, PMF.ofFintype_apply]

private theorem map_outcome_apply (a b : Stop M W) (x : Witness M) :
    ((fineGiven E a).map (outcome a)) (outcome b x) =
      if a = b then fineGiven E a x else 0 := by
  rw [PMF.map_apply, tsum_fintype]
  have eq (y : Witness M) : outcome b x = outcome a y ↔ b = a ∧ x = y := by
    change outcomeEquiv (b,x) = outcomeEquiv (a,y) ↔ _
    rw [outcomeEquiv.injective.eq_iff, Prod.mk.injEq]
  simp_rw [eq]
  by_cases same : a = b
  · subst a
    simp
  · simp [same, Ne.symm same]

/-- The joint fine terminal read is the stopped prior followed by the
conditioned fine instrument at the sampled stop. -/
theorem terminalLaw_eq_stopped_bind : terminalLaw (W := W) E =
    (stoppedLaw (W := W) E).bind (fun a => (fineGiven E a).map (outcome a)) := by
  apply PMF.ext
  intro v
  obtain ⟨⟨a,x⟩,rfl⟩ := outcomeEquiv.surjective v
  change terminalLaw E (outcome a x) =
    ((stoppedLaw E).bind fun b => (fineGiven E b).map (outcome b)) (outcome a x)
  rw [stoppedFine_atom, PMF.bind_apply, tsum_fintype]
  simp only [map_outcome_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable {n C : ℕ} {Key : Type} [Fintype Key] {hash : Key → Bits n → Message}
  {P : Program hash C W} [NeZero C] {fair : NativeTrialCoupling.FairBranch P} {keys : PMF Key}

abbrev Prefix (P : Program hash C W) := Fin C × Fin P.prefixes

/-- The compiler samples the copy and recorded prefix before the key. -/
def compilerPrefixLaw (P : Program hash C W) : PMF (Prefix P) :=
  (PMF.uniformOfFintype (Fin C)).bind fun i => (P.prefixLaw i).map (fun p => (i,p))

omit [NeZero W] [Fintype Key] in
private theorem preKey_eq (P : Program hash C W) (keys : PMF Key) :
    preKey P keys = (compilerPrefixLaw P).bind (fun a => keys.map fun k => (a.1,a.2,k)) := by
  simp [preKey, compilerPrefixLaw, PMF.bind_bind, PMF.bind_map, Function.comp_def]

/-- Match the stopped copy and prefix distribution before running the terminal gates. For
each positive-weight stopped state, these gates implement the routed key and suffix. -/
structure GateCut (E : Execution M) (fair : NativeTrialCoupling.FairBranch P) (keys : PMF Key) where
  locate : Stop M W → Prefix P
  route : Stop M W → Witness M → Option (Key × Fin P.suffixes)
  marginal : (stoppedLaw (W := W) E).map locate = compilerPrefixLaw P
  gates : ∀ a, 0 < (stopped E a).trace.re → ∀ k j, ∃ amplitude : ℂ,
    ‖amplitude‖^2 = (keys k * fair.suffix (locate a).1 (locate a).2 k false j).toReal ∧
    Nonempty (Gates (NativeTrialCoupling.history P (locate a).1 ((locate a).2,k,j)) amplitude
      (E.unitary (M.alive a.2.1) a.2.2.1) (E.read (M.alive a.2.1) a.2.2.1)
      (fun x => decide (route a x = some (k,j))) (conditioned E a) (conditioned_pos E a))

namespace GateCut

variable {E} (A : GateCut E fair keys)

/-- Attach the recorded copy and prefix to the gate's key and suffix read. -/
def routed (a : Stop M W) (x : Witness M) : Option (Fin C × P.Path) :=
  (A.route a x).map fun z => ((A.locate a).1,(A.locate a).2,z.1,z.2)

/-- Read the compiler row from the chronological stop and measured fine label. -/
def read (v : Outcome M W) : Option (Fin C × P.Path) :=
  A.routed (outcomeEquiv.symm v).1 (outcomeEquiv.symm v).2

omit [Fintype Key] in
@[simp] theorem read_outcome (a : Stop M W) (x : Witness M) :
    A.read (outcome a x) = A.routed a x := by
  change A.routed (outcomeEquiv.symm (outcomeEquiv (a,x))).1
    (outcomeEquiv.symm (outcomeEquiv (a,x))).2 = _
  rw [Equiv.symm_apply_apply]

private def afterPrefix (a : Prefix P) : PMF (Option (Fin C × P.Path)) :=
  keys.bind fun k => continuationLaw fair (a.1,a.2,k)

private theorem conditional_read (a : Stop M W) (live : 0 < (stopped E a).trace.re) :
    (fineGiven E a).map (A.routed a) = afterPrefix (fair := fair) (keys := keys) (A.locate a) := by
  rw [fineGiven, dite_eq_left live]
  unfold conditionedFineLaw
  exact keyed_continuation fair keys (A.locate a).1 (A.locate a).2
    (E.unitary (M.alive a.2.1) a.2.2.1) (E.read (M.alive a.2.1) a.2.2.1) (A.route a)
    (conditioned E a) (conditioned_pos E a) _ (A.gates a live)

/-- The fully routed fine read follows from the actual gates and the
chronological marginal, with no conditioning on zero-probability stops. -/
theorem readout : (terminalLaw E).map A.read = (preKey P keys).bind (continuationLaw fair) := by
  rw [terminalLaw_eq_stopped_bind, PMF.map_bind, preKey_eq, PMF.bind_bind]
  simp only [PMF.map_comp, PMF.bind_map]
  change ((stoppedLaw E).bind fun a => (fineGiven E a).map (A.read ∘ outcome a)) =
    (compilerPrefixLaw P).bind (afterPrefix (fair := fair) (keys := keys))
  rw [← A.marginal, PMF.bind_map]
  apply PMF.ext
  intro u
  simp only [PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases live : 0 < (stopped E a).trace.re
  · have routeEq : A.read ∘ outcome a = A.routed a := funext (A.read_outcome a)
    rw [routeEq, A.conditional_read a live, Function.comp_apply]
  · have zero : (stopped E a).trace.re = 0 :=
      le_antisymm (le_of_not_gt live) (stopped_trace_nonneg E a)
    simp [stoppedLaw, stoppedWeight, zero, PMF.ofFintype_apply]

/-- A routed atom of the actual fine measurement has the compiler's forced
phase-two mass, scaled by the uniform copy draw. -/
theorem forced (i : Fin C) (z : P.Path) :
    fair.forcedWeight keys i z * (NativeTrialCoupling.history P i z).transition =
      (C : ℝ) * ∑ v : Outcome M W, if A.read v = some (i,z) then weight E v else 0 := by
  have atoms := congrArg (fun p : PMF (Option (Fin C × P.Path)) => (p (some (i,z))).toReal) A.readout
  change ((terminalLaw E).map A.read (some (i,z))).toReal = _ at atoms
  have physical : ((terminalLaw E).map A.read (some (i,z))).toReal =
      ∑ v : Outcome M W, if A.read v = some (i,z) then weight E v else 0 := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro v _
      by_cases eq : A.read v = some (i,z)
      · simp [eq, terminalLaw, PMF.ofFintype_apply, ENNReal.toReal_ofReal (weight_nonneg E v)]
      · simp [eq, Ne.symm eq]
    · intro v _
      split
      · exact (terminalLaw E).apply_ne_top v
      · simp
  rw [physical, reflected_fiber fair keys i z] at atoms
  rw [atoms, mul_comm (C : ℝ), div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne C))]

variable {F : Family M} {D : Terminal F E W}

/-- Supply the wire identities to turn the physical gate cut into the
single-stop comparison used by the compiler bound. -/
def comparison (width : F.input + 1 = n) (key : Bits F.setup.keyWidth → Key)
    (hashWire : ∀ raw x, hash (key raw) x = F.primitives.targetHash (List.ofFn raw) (List.ofFn x))
    (header : ∀ v (u : Fin C × P.Path), 0 < weight E v → A.read v = some u →
      ∃ x : Fin M.witnesses, v.2.2.2.2.2.2 = some x ∧
        ∃ head : CopySetup.Header F.input F.setup.keyWidth,
          F.setup.parseHeader (r₁ := F.firstRounds) (D.raw v.2.2.1 (some x)).transcript = some head ∧
          key head.key = u.2.2.1 ∧ head.hash = (P.row u.1 u.2.1 u.2.2.1 u.2.2.2).digest)
    (saved : ∀ v (u : Fin C × P.Path), 0 < weight E v → A.read v = some u → ∀ l,
      P.list u.1 u.2.1 l = ((savedWords v)[l.val]?).bind (InteractiveHashing.decodeBits n)) :
    Comparison P keys D where
  fair := fair
  read := A.read
  width := width
  key := key
  hashWire := hashWire
  header := header
  saved := saved
  forced i z _ := A.forced i z

end GateCut

end
end OwfCommit.NativeTerminalGateCut
