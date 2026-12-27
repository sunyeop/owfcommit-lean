import OwfCommit.Binding.NativePublicCompiler

/-! The actual fine terminal trial retains the coarse prefix and refines only
the final readout. The compiler can be matched to this shorter execution. -/
namespace OwfCommit.NativeTerminalTrial

open ClassicalInteraction CompilerTarget HonestOpening NativeRecordingTree
open RecorderArgument RecorderFirstOccurrence RecorderInstrument RecorderMarginals
open RecordingCoverage TwoPhaseCommitment Matrix
open scoped Classical ComplexOrder ENNReal

noncomputable section

variable {M : Machines} {E : Execution M} {W : ℕ} [NeZero W]

abbrev Outcome (M : Machines) (W : ℕ) :=
  Fin M.T × M.Label × FineOutcome (Fin M.roots) (Fin M.values) (Fin M.labels) (Fin M.witnesses) W

def block (E : Execution M) (v : Outcome M W) : JointOperator M.dim M.reference :=
  ((E.plan v.2.1).lookaheadFine W (E.fine v.2.1)).branch v.2.2 (E.Q.block v.1 v.2.1)

def weight (E : Execution M) (v : Outcome M W) : ℝ := (block E v).trace.re / (M.T : ℝ)

theorem weight_nonneg (E : Execution M) (v : Outcome M W) : 0 ≤ weight E v :=
  div_nonneg (Complex.nonneg_iff.mp (((E.plan v.2.1).lookaheadFine W (E.fine v.2.1)).branch_pos _
    (E.Q.block_pos _ _)).trace_nonneg).1 (Nat.cast_nonneg _)

def missing (v : Outcome M W) : Prop :=
  RecorderFirstOccurrence.missing v.2.2.2.1.val
    (v.2.2.2.2.1, v.2.2.2.2.2.1, M.forget v.2.2.2.2.2.2)

private theorem coarse_event (E : Execution M) (t : Fin M.T) (c : M.Label)
    (ω : Fin M.roots) (j : Fin W) (h : History (Fin M.values) (Fin M.labels) j.val)
    (e : Fin M.values) :
    (∑ a : Option (Fin M.labels), if RecorderFirstOccurrence.missing j.val (h,e,a) then
        ((E.plan c).liveProbe W |>.branch ⟨ω,j,h,e,a⟩ (E.Q.block t c)).trace.re else 0) =
      ∑ x : Option (Fin M.witnesses), if missing (t,c,⟨ω,j,h,e,x⟩) then
        (block E (t,c,⟨ω,j,h,e,x⟩)).trace.re else 0 := by
  have trace (a : Option (Fin M.labels)) :
      ((E.plan c).liveProbe W |>.branch ⟨ω,j,h,e,a⟩ (E.Q.block t c)).trace.re =
        ∑ x : Option (Fin M.witnesses), if M.forget x = a then
          (block E (t,c,⟨ω,j,h,e,x⟩)).trace.re else 0 := by
    rw [(E.plan c).liveProbe_branch_eq_lookahead, (E.plan c).lookahead_branch,
      (E.plan c).lookaheadAt_branch, (E.plan c).terminal_branch, Matrix.trace_smul,
      Complex.real_smul, Complex.re_ofReal_mul, E.refines c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : M.forget x = a <;> simp [hx, block, Plan.lookaheadFine_branch,
      Matrix.trace_smul, Complex.real_smul]
  simp_rw [trace, Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (M.forget x)]
  · by_cases hx : RecorderFirstOccurrence.missing j.val (h,e,M.forget x) <;> simp [missing, hx]
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

/-- The unlisted event is exactly the live missing mass when the terminal
readout retains a fine witness. Earlier measurements keep their coarse labels. -/
theorem missing_eq (E : Execution M) :
    E.missing W = ∑ v : Outcome M W, if missing v then weight E v else 0 := by
  have atContext (t : Fin M.T) (c : M.Label) :
      liveMissing (E.plan c) W (E.Q.block t c) =
        ∑ u : FineOutcome (Fin M.roots) (Fin M.values) (Fin M.labels) (Fin M.witnesses) W,
          if missing (t,c,u) then (block E (t,c,u)).trace.re else 0 := by
    unfold liveMissing eventMass
    simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun j _ => ?_
    exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun e _ => coarse_event E t c ω j h e
  unfold Execution.missing RecorderFirstOccurrence.missingMass
  simp only [atContext, Finset.sum_div, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun v _ => ?_
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : missing (t,(v,p,c),u) <;> simp [hu, weight]

private theorem positive_sum_has_pos {X : Type} [Fintype X] (f : X → ℝ)
    (positive : 0 < ∑ x, f x) : ∃ x, 0 < f x := by
  by_contra! absent
  exact positive.not_ge (Finset.sum_nonpos fun x _ => absent x)

/-- Every positive physical fine stop has a positive virtual extension.
The extension is used only to transport proofs about the witnessed opening. -/
theorem exists_extension (E : Execution M) (t : Fin M.T) (c : M.Label) (ω : Fin M.roots)
    (j : Fin W) (h : History (Fin M.values) (Fin M.labels) j.val)
    (e : Fin M.values) (x : Option (Fin M.witnesses))
    (positive : 0 < weight E (t,c,⟨ω,j,h,e,x⟩)) :
    ∃ H : History (Fin M.values) (Fin M.labels) W, ∃ y : Fin W → Option (Fin M.witnesses),
      atPrefixRecord W j H = (h,e,M.forget x) ∧ y j = x ∧ 0 < E.weight ((t,c,⟨ω,H⟩),y) := by
  let s := (h,e,M.forget x)
  let ρ := (E.plan c).root.branch ω (E.Q.block t c)
  let q := fineFiber (E.plan c) (E.fine c) M.forget ω j.val ρ s
  have ρpos : ρ.PosSemidef := (E.plan c).root.branch_pos _ (E.Q.block_pos _ _)
  have hx : 0 < q x := by
    have pos := (div_pos_iff.mp positive).resolve_right
      (fun neg => (Nat.cast_nonneg M.T : 0 ≤ (M.T : ℝ)).not_gt neg.2)
    have terminal : (block E (t,c,⟨ω,j,h,e,x⟩)).trace.re = (W : ℝ)⁻¹ * q x := by
      simp [block, Plan.lookaheadFine_branch, q, s, ρ, fineFiber,
        Matrix.trace_smul, Complex.real_smul]
    rw [terminal] at pos
    exact ((mul_pos_iff.mp pos.1).resolve_right
      (fun neg => (inv_nonneg.mpr (Nat.cast_nonneg W) : 0 ≤ (W : ℝ)⁻¹).not_gt neg.1)).2
  have total : 0 < ∑ y, q y := hx.trans_le (Finset.single_le_sum
    (fun y _ => fineFiber_nonneg _ _ _ _ _ ρpos _ y) (Finset.mem_univ x))
  let test (a : History (Fin M.values) (Fin M.labels) j.val × Fin M.values × Option (Fin M.labels)) : ℝ :=
    if a = s then 1 else 0
  have project : (∑ H, ((E.plan c).runCycles ω W |>.branch H ρ).trace.re *
      test (atPrefixRecord W j H)) = ∑ y, q y := by
    change scoreMass ((E.plan c).runCycles ω W) ρ (fun H => test (atPrefixRecord W j H)) = _
    rw [joint_prefix_score]
    unfold scoreMass
    rw [Finset.sum_eq_single s]
    · simpa [test, q] using (fineFiber_sum _ _ _ (E.refines c) ω j.val ρ s).symm
    · intro a _ ha
      simp [test, ha]
    · simp
  obtain ⟨H, hH⟩ := positive_sum_has_pos _ (project.symm ▸ total)
  have hpre : atPrefixRecord W j H = s := by
    by_contra different
    simp [test, different] at hH
  have pathPos : 0 < (((E.plan c).runCycles ω W).branch H ρ).trace.re := by
    simpa [test, hpre] using hH
  let z : RootPath M.Label (Fin M.roots) (Fin M.values) (Fin M.labels) M.T W := (t,c,⟨ω,H⟩)
  have selected : 0 < fineConditional E.Q E.plan E.fine M.forget z j x := by
    change 0 < normalizeMass (fineFiber _ _ _ _ _ _ _) none x
    rw [hpre]
    rw [normalizeMass, ite_eq_right total.ne']
    exact div_pos hx total
  have existsPoint (i : Fin W) : ∃ a, 0 < fineConditional E.Q E.plan E.fine M.forget z i a :=
    positive_sum_has_pos _ (by rw [fineConditional_total]; norm_num)
  let y (i : Fin W) := if i = j then x else (existsPoint i).choose
  have points (i : Fin W) : 0 < fineConditional E.Q E.plan E.fine M.forget z i (y i) := by
    by_cases hi : i = j
    · subst i
      simpa [y] using selected
    · simpa [y, hi] using (existsPoint i).choose_spec
  refine ⟨H,y,hpre,by simp [y],?_⟩
  change 0 < liveWeight E.Q (fun c => (E.plan c).virtual W) z *
    ∏ i, fineConditional E.Q E.plan E.fine M.forget z i (y i)
  apply mul_pos _ (Finset.prod_pos fun i _ => points i)
  unfold liveWeight
  change 0 < (((E.plan c).virtual W).branch ⟨ω,H⟩ (E.Q.block t c)).trace.re / (M.T : ℝ)
  rw [(E.plan c).virtual_branch]
  exact div_pos pathPos (by positivity)

/-- The actual fine stop gives both accepted bit openings of the same
transcript. Its measured string is the recorded first-branch string. -/
theorem checked {F : Family M} (D : Terminal F E W) (t : Fin M.T) (c : M.Label)
    (ω : Fin M.roots) (j : Fin W) (h : History (Fin M.values) (Fin M.labels) j.val)
    (e : Fin M.values) (x : Fin M.witnesses)
    (positive : 0 < weight E (t,c,⟨ω,j,h,e,some x⟩)) :
    let raw := D.raw ω (some x)
    ∃ (observed : Checked F ω raw.transcript raw.bit raw.answer),
      M.wire (M.string x) = List.ofFn observed.σ ∧
      ∃ answer, Nonempty (Checked F ω raw.transcript (!raw.bit) answer) := by
  obtain ⟨H,y,hpre,hy,_⟩ := exists_extension E t c ω j h e (some x) positive
  let z : M.Path W := ((t,c,⟨ω,H⟩),y)
  have live : 0 < terminalMass E z j := by
    change 0 < (terminalBlock E ((t,c,⟨ω,H⟩),y) j).trace.re
    unfold terminalBlock
    dsimp only
    rw [hpre, hy]
    exact ((div_pos_iff.mp positive).resolve_right
      (fun neg => (Nat.cast_nonneg M.T : 0 ≤ (M.T : ℝ)).not_gt neg.2)).1
  obtain ⟨observed,initial,output,word,_,_,_,_⟩ := D.measured z j x hy live
  have initialPositive : 0 < initial.mass := by
    rw [BeforeReflection.mass, output]
    exact live
  rw [← hy]
  exact ⟨observed,word,initial.opposite_support initialPositive⟩

def savedWords (v : Outcome M W) : List Message :=
  (History.candidates v.2.2.2.1.val v.2.2.2.2.1).map M.wire

omit [NeZero W] in
theorem savedWords_length_le (v : Outcome M W) : (savedWords v).length ≤ W := by
  unfold savedWords
  rw [List.length_map]
  exact (History.candidates_length_le _ _).trans v.2.2.2.1.isLt.le

/-- Each word saved strictly before the physical stop is an actual valid
opening string, with the native root width. -/
theorem savedWords_typed {F : Family M} (D : Terminal F E W) (v : Outcome M W)
    (positive : 0 < weight E v) (word : Message) (saved : word ∈ savedWords v) :
    ∃ x : Bits (F.input+1), word = List.ofFn x := by
  rcases v with ⟨t,c,ω,j,h,e,x⟩
  obtain ⟨a,listed,rfl⟩ := List.mem_map.mp saved
  obtain ⟨i,atI⟩ := (mem_candidates_iff j.val h a).mp listed
  obtain ⟨H,y,earlierPrefix,_,live⟩ := exists_extension E t c ω j h e x positive
  let z : M.Path W := ((t,c,⟨ω,H⟩),y)
  let i' := i.castLT (i.isLt.trans j.isLt)
  have accepted : rootTrial z i' = some a := by
    have earlier := atPrefixRecord_earlier W j H i
    rw [earlierPrefix] at earlier
    exact (congrArg Prod.snd earlier).symm.trans atI
  obtain ⟨agree,pos⟩ := decorated_terminal_support E.Q E.plan W E.fine M.forget E.refines z i' live
  have hforget : M.forget (z.2 i') = some a := agree.trans accepted
  cases hy : z.2 i' with
  | none => simp [Machines.forget,hy] at hforget
  | some k =>
      have hk : M.string k = a := by simpa [Machines.forget,hy] using hforget
      obtain ⟨opening,_,_,serial,_,_,_,_⟩ := D.measured z i' k hy pos
      exact ⟨opening.σ,hk ▸ serial⟩

variable {n C : ℕ} {Key : Type} [Fintype Key] {hash : Key → Bits n → Message}
  {P : Program hash C W} {keys : PMF Key} {F : Family M} {D : Terminal F E W}

/-- A readout of the actually forced trial labels its classical compiler row.
The row formula compares the single-stop Born probability with the forced
continuation, before testing whether the row's digest is on the saved list. -/
structure Comparison (P : Program hash C W) (keys : PMF Key) (D : Terminal F E W) where
  fair : NativeTrialCoupling.FairBranch P
  read : Outcome M W → Option (Fin C × P.Path)
  width : F.input + 1 = n
  key : Bits F.setup.keyWidth → Key
  hashWire : ∀ raw x, hash (key raw) x = F.primitives.targetHash (List.ofFn raw) (List.ofFn x)
  header : ∀ v (u : Fin C × P.Path), 0 < weight E v → read v = some u →
    ∃ x : Fin M.witnesses, v.2.2.2.2.2.2 = some x ∧
      ∃ head : CopySetup.Header F.input F.setup.keyWidth,
        F.setup.parseHeader (r₁ := F.firstRounds) (D.raw v.2.2.1 (some x)).transcript = some head ∧
        key head.key = u.2.2.1 ∧ head.hash = (P.row u.1 u.2.1 u.2.2.1 u.2.2.2).digest
  saved : ∀ v (u : Fin C × P.Path), 0 < weight E v → read v = some u → ∀ l,
    P.list u.1 u.2.1 l = ((savedWords v)[l.val]?).bind (InteractiveHashing.decodeBits n)
  forced : ∀ i z, P.phase i z = false →
    fair.forcedWeight keys i z * (NativeTrialCoupling.history P i z).transition =
      (C : ℝ) * ∑ v : Outcome M W, if read v = some (i,z) then weight E v else 0

namespace Comparison

variable (A : Comparison P keys D)

omit [Fintype Key] in
/-- A trial whose compiler row survived the stopping rule has an accepted
word absent from the previously measured list. -/
theorem missing_of_retained (v : Outcome M W) (u : Fin C × P.Path)
    (positive : 0 < weight E v) (read : A.read v = some u)
    (hit : P.hit u.1 u.2) (phase : P.phase u.1 u.2 = false) : missing v := by
  obtain ⟨x,hx,head,parsed,key,digest⟩ := A.header v u positive read
  rcases v with ⟨t,c,ω,j,h,e,b⟩
  change b = some x at hx
  subst b
  obtain ⟨opened,serial,_⟩ := checked D t c ω j h e x positive
  obtain ⟨⟨first,recorded,_⟩,_⟩ := F.setup.decoded_branch2 (F.code ω) opened.verified
  obtain ⟨header,headerEq,_,_,_,_,_,checkedHash⟩ := F.setup.recordedFirst_fields (F.code ω) recorded
  have same : header = head := Option.some.inj (headerEq.symm.trans parsed)
  subst header
  let σ := NativeTrialCoupling.castWord A.width opened.σ
  have wire : M.wire (M.string x) = List.ofFn σ :=
    serial.trans (NativeTrialCoupling.castWord_serialized A.width opened.σ).symm
  have hashed : hash u.2.2.1 σ = (P.row u.1 u.2.1 u.2.2.1 u.2.2.2).digest := by
    calc
      _ = hash (A.key head.key) σ := congrArg (fun k => hash k σ) key.symm
      _ = _ := by rw [A.hashWire, NativeTrialCoupling.castWord_serialized, checkedHash, digest]
  refine ⟨M.string x,rfl,?_⟩
  intro prior
  have listed : M.wire (M.string x) ∈ savedWords (t,c,⟨ω,j,h,e,some x⟩) :=
    List.mem_map.mpr ⟨_,prior,rfl⟩
  obtain ⟨i,inside,get⟩ := List.mem_iff_getElem.mp listed
  let l : Fin W := ⟨i,inside.trans_le (savedWords_length_le _)⟩
  have entry : P.list u.1 u.2.1 l = some σ := by
    rw [A.saved _ u positive read l]
    have atEntry : (savedWords (t,c,⟨ω,j,h,e,some x⟩))[l.val]? = some (M.wire (M.string x)) :=
      List.getElem?_eq_some_iff.mpr ⟨inside,get⟩
    rw [atEntry,wire]
    exact InteractiveHashing.decodeBits_ofFn σ
  have btrue := hit.mpr ⟨l,σ,entry,hashed⟩
  exact Bool.false_ne_true (phase.symm.trans btrue)

private def selected (v : Outcome M W) (u : Fin C × P.Path) : Prop :=
  A.read v = some u ∧ P.hit u.1 u.2 ∧ P.phase u.1 u.2 = false

include A in
/-- Comparing with one forced continuation keeps the factor from sampling the
fair branch in the real compiler. Each physical trial label is counted once. -/
theorem bound : NativePublicCompiler.branchTotal P keys false ≤ (C : ℝ) * E.missing W / 2 := by
  have row (u : Fin C × P.Path) : (P.block keys u.1 u.2).branchMass (P.phase u.1 u.2) false =
      (C : ℝ) * (∑ v, if A.selected v u then weight E v else 0) / 2 := by
    rw [P.block_mass]
    by_cases live : P.hit u.1 u.2 ∧ P.phase u.1 u.2 = false
    · rw [Program.transitionOn, ite_eq_left live, A.fair.weight_false keys u.1 u.2 live.2]
      rw [div_mul_eq_mul_div]
      change (A.fair.forcedWeight keys u.1 u.2 * (NativeTrialCoupling.history P u.1 u.2).transition) / 2 = _
      rw [A.forced _ _ live.2]
      simp [selected,live]
    · simp [Program.transitionOn,selected,live]
  have atLabel (v : Outcome M W) : (∑ u, if A.selected v u then weight E v else 0) ≤
      if missing v then weight E v else 0 := by
    have nonneg : 0 ≤ (if missing v then weight E v else 0) := by
      split
      · exact weight_nonneg E v
      · exact le_rfl
    cases read : A.read v with
    | none => simpa [selected,read] using nonneg
    | some u =>
        rw [Finset.sum_eq_single u]
        · by_cases live : A.selected v u
          · rw [ite_eq_left live]
            rcases (weight_nonneg E v).eq_or_lt with zero | pos
            · simp [← zero]
            · rw [ite_eq_left (A.missing_of_retained v u pos live.1 live.2.1 live.2.2)]
          · simpa [live] using nonneg
        · intro a _ diff
          simp [selected,read,Ne.symm diff]
        · simp
  calc
    _ = ∑ u : Fin C × P.Path, (P.block keys u.1 u.2).branchMass (P.phase u.1 u.2) false := by
      unfold NativePublicCompiler.branchTotal
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact P.index.sum_comp fun z => (P.block keys i z).branchMass (P.phase i z) false
    _ = (C : ℝ) * (∑ v, ∑ u, if A.selected v u then weight E v else 0) / 2 := by
      simp_rw [row, ← Finset.sum_div, ← Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      rw [missing_eq]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun v _ => atLabel v) (Nat.cast_nonneg C)) (by norm_num)

end Comparison

section Mixture

variable {Θ : Type} [Fintype Θ] {K : Θ → Machines} {runs : ∀ θ, Execution (K θ)}
  {codes : ∀ θ, Family (K θ)}
  {terminal : ∀ θ, Terminal (codes θ) (runs θ) W}

/-- The shared compiler reuses its forced single-stop comparison in each
positive public context, with the original context probabilities. -/
theorem mixture_bound (P : Program hash C W) (keys : PMF Key) (μ : PMF Θ)
    (law : Θ → Fin C → PMF (Fin P.prefixes))
    (mix : ∀ i, P.prefixLaw i = μ.bind (fun θ => law θ i))
    (compare : ∀ θ, μ θ ≠ 0 → Nonempty
      (Comparison (NativePublicCompiler.withPrefix P (law θ)) keys (terminal θ))) :
    NativePublicCompiler.branchTotal P keys false ≤ NativePublicCompiler.mixedMissing μ runs C W / 2 := by
  rw [NativePublicCompiler.branchTotal_mixture P μ law mix, NativePublicCompiler.mixedMissing, Finset.sum_div]
  refine Finset.sum_le_sum fun θ _ => ?_
  by_cases absent : μ θ = 0
  · simp [absent]
  · obtain ⟨A⟩ := compare θ absent
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left A.bound ENNReal.toReal_nonneg

theorem mixture_bound_full (P : Program hash C W) (keys : PMF Key) (μ : PMF Θ)
    (law : Θ → Fin C → PMF (Fin P.prefixes))
    (mix : ∀ i, P.prefixLaw i = μ.bind (fun θ => law θ i))
    (compare : ∀ θ, μ θ ≠ 0 → Nonempty
      (Comparison (NativePublicCompiler.withPrefix P (law θ)) keys (terminal θ))) :
    NativePublicCompiler.branchTotal P keys false ≤ NativePublicCompiler.mixedMissing μ runs C W := by
  apply (mixture_bound P keys μ law mix compare).trans
  apply div_le_self _ (by norm_num)
  unfold NativePublicCompiler.mixedMissing
  refine Finset.sum_nonneg fun θ _ => ?_
  rw [missing_eq]
  apply mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (Nat.cast_nonneg _) _)
  apply Finset.sum_nonneg
  intro v _
  split
  · exact weight_nonneg _ _
  · exact le_rfl

/-- The compiler accepts either the decorated coupling or the direct
single-stop readout of its actual forced continuation. -/
inductive Evidence (P : Program hash C W) (μ : PMF Θ) (keys : PMF Key)
    (terminal : ∀ θ, Terminal (codes θ) (runs θ) W) : Prop
  | coupled (realization : NativePublicCompiler.Realizations P μ keys terminal)
  | measured (law : Θ → Fin C → PMF (Fin P.prefixes))
      (mix : ∀ i, P.prefixLaw i = μ.bind (fun θ => law θ i))
      (compare : ∀ θ, μ θ ≠ 0 → Nonempty
        (Comparison (NativePublicCompiler.withPrefix P (law θ)) keys (terminal θ)))

theorem Evidence.bound {P : Program hash C W} {μ : PMF Θ} {keys : PMF Key}
    (evidence : Evidence P μ keys terminal) :
    NativePublicCompiler.branchTotal P keys false ≤ NativePublicCompiler.mixedMissing μ runs C W := by
  cases evidence with
  | coupled realization =>
      obtain ⟨law,mix,localRuns⟩ := realization
      exact NativePublicCompiler.branchTwo_le P μ law mix keys localRuns
  | measured law mix compare => exact mixture_bound_full P keys μ law mix compare

end Mixture

end
end OwfCommit.NativeTerminalTrial
