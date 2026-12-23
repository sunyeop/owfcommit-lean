import V19CHVStartupPadding
import V19CHVStartupRoutingWires
import V19CHVStartupRoutingNative
import V19CHVStartupRoutingObservation
import V19CanonicalFlagCoordinates

/-! Execute a registered sender operation after the original fixed startup.
The active wires are the original sender and a fresh measured environment.
The startup's purifying reference and the other CHV banks are spectators. -/
namespace OwfCommit.V19CHVStartupRouting

open ClassicalInteraction Matrix NativeSenderOpening ProverInstruments RewindCircuit SimulatorCost
open V19GateOpening V19FiniteFlagPhase V19UniformInverter V19CHVRegisteredStartup
open V19CHVStartupWirePadding V19CHVStartupRoutingWires
open scoped Classical ENNReal

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 1900

private abbrev memoryBits (u : V19UniformSender.Program) (n : ℕ) := V19UniformSender.width u n
private abbrev refBits (u : V19UniformSender.Program) (n : ℕ) := (V19UniformSender.source u n).word.env

private abbrev operation (u : V19UniformSender.Program) (n j : ℕ) (t : Transcript) (c : Message) :=
  (V19UniformSender.operation u n (.send n j t c)).1

abbrev workBits (u : V19UniformSender.Program) (n j : ℕ) (t : Transcript) (c : Message) :=
  (operation u n j t c).env

private def castWord {a b : ℕ} (h : a = b) (W : List (Step V19FiniteGateSet.gates a)) :
    List (Step V19FiniteGateSet.gates b) := h ▸ W

private theorem castWord_length {a b : ℕ} (h : a = b) (W : List (Step V19FiniteGateSet.gates a)) :
    (castWord h W).length = W.length := by subst b; rfl

/-- The original parsed send word in the register order sender | fresh work. -/
def sendWord (u : V19UniformSender.Program) (n j : ℕ) (t : Transcript) (c : Message) :
    WireWord (memoryBits u n+workBits u n j t c) :=
  castWord (Nat.pow_add 2 _ _).symm (operation u n j t c).gates

/-- Readdress the send on sender | startup reference | fresh work. The two
parts are both literal opcode words emitted by the original interpreter. -/
def startupSend (u : V19UniformSender.Program) (n j : ℕ) (t : Transcript) (c : Message) :
    WireWord (startupQubits u n+workBits u n j t c) :=
  padWord (workBits u n j t c) (uniformWord u n) ++
    routeWord (memoryBits u n) (refBits u n) (workBits u n j t c) (sendWord u n j t c)

/-- The other source/root registers can be added as arbitrary extra wires. -/
def startupSendWithBanks (u : V19UniformSender.Program) (n j : ℕ) (t : Transcript) (c : Message) (banks : ℕ) :
    WireWord (startupQubits u n+workBits u n j t c+banks) :=
  padWord banks (startupSend u n j t c)

theorem startupSendWithBanks_length (u : V19UniformSender.Program) (n j : ℕ) (t : Transcript) (c : Message)
    (banks : ℕ) : (startupSendWithBanks u n j t c banks).length ≤ 2*u.gates.fuel n := by
  rw [startupSendWithBanks,padWord_length,startupSend,List.length_append,padWord_length,routeWord_length,
    sendWord,castWord_length,two_mul]
  exact Nat.add_le_add (uniformWord_length u n)
    ((Nat.le_add_left _ _).trans (V19UniformSender.operation_size u n (.send n j t c)))

theorem startupSendWithBanks_polynomial (u : V19UniformSender.Program) :
    ∃ C k : ℕ, ∀ n j t c banks, (startupSendWithBanks u n j t c banks).length ≤ C*(n+1)^k := by
  refine ⟨2*u.gates.coefficient,u.gates.degree,?_⟩
  intro n j t c banks
  simpa only [V19UniformWordMachine.Machine.fuel,Nat.mul_assoc] using
    startupSendWithBanks_length u n j t c banks

noncomputable section

private theorem pair_index (p e : ℕ) (i : Fin (2^p)) (a : Fin (2^e)) :
    pairBasis p e (i,a) = Fin.cast (Nat.pow_add 2 p e).symm (finProdFinEquiv (i,a)) := by
  apply Fin.ext
  rw [pairBasis_apply,V19CanonicalFlagCoordinates.basis_append_val,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  change i.val*2^e+a.val = a.val+2^e*i.val
  ring

open private OwfCommit.V19SZKPhaseLayout.binary_zero from V19SZKPhaseLayout

private theorem zero_index (p : ℕ) : zeroBasis p = 0 := by
  change (V19NPFastBinary.binary p) (fun _ => false) = 0
  rw [V19NPFastBinary.binary_eq]
  exact OwfCommit.V19SZKPhaseLayout.binary_zero p

open private OwfCommit.V19SharedOpeningProgram.noGate OwfCommit.V19SharedOpeningProgram.fromBlock
  from V19SharedOpeningProgram
open private OwfCommit.InstrumentDilation.discard_slice from InstrumentDilation

private theorem cast_blank {d m : ℕ} (same : d = m) (w : V19SharedOpening.Word d d)
    (blank : ∀ i, w.blank i = finProdFinEquiv (i,0)) (i : Fin m) :
    (same ▸ w : V19SharedOpening.Word m m).blank i = finProdFinEquiv (i,0) := by
  subst m
  exact blank i

private theorem adaptive_blank (u : V19UniformSender.Program) (n d : ℕ) (query : Message)
    {w : V19SharedOpening.Word d d} (loaded : V19SharedOpeningProgram.adaptive u n d query = some w)
    (i : Fin d) : w.blank i = finProdFinEquiv (i,0) := by
  unfold V19SharedOpeningProgram.adaptive at loaded
  cases ran : u.gates.run n query with
  | none => simp [ran] at loaded
  | some out =>
    cases parsed : V19GateStream.decode out.output with
    | none => simp [ran,parsed] at loaded
    | some block =>
      by_cases dim : 2^Nat.clog 2 d = d
      · by_cases fit : Nat.clog 2 d ≤ block.qubits
        · simp [ran,parsed,dim,fit] at loaded
          subst w
          exact cast_blank dim _ (fun _ => rfl) i
        · simp [ran,parsed,dim,fit] at loaded
      · simp [ran,dim] at loaded

private theorem operation_blank (u : V19UniformSender.Program) (n j : ℕ) (t : Transcript) (c : Message)
    (i : Fin (2^memoryBits u n)) : (operation u n j t c).blank i = finProdFinEquiv (i,0) := by
  unfold operation V19UniformSender.operation
  split
  · rename_i w loaded
    exact adaptive_blank u n (V19UniformSender.memory u n) _ loaded i
  · rfl

private theorem castWord_entry {a b : ℕ} (h : a = b) (w : List (Step V19FiniteGateSet.gates a)) (i j : Fin b) :
    run (castWord h w) i j = run w (Fin.cast h.symm i) (Fin.cast h.symm j) := by subst b; rfl

private abbrev registered (P : BitProtocol) (u : V19UniformSender.Program) (n : ℕ) :=
  V19UniformSender.registered P u n

private abbrev exactSend (P : BitProtocol) (u : V19UniformSender.Program) (n j : ℕ) (t : Transcript) (c : Message) :=
  (registered P u n).send j t c

def sendKraus (P : BitProtocol) (u : V19UniformSender.Program) (n j : ℕ) (t : Transcript) (c : Message)
    (a : Fin (2^workBits u n j t c)) : Operator (2^memoryBits u n) :=
  V19MeasuredGateError.kraus _ _ (exactSend P u n j t c).word.targetColumns a

private theorem sendKraus_entry (P : BitProtocol) (u : V19UniformSender.Program) (n j : ℕ)
    (t : Transcript) (c : Message) (i l : Fin (2^memoryBits u n)) (a : Fin (2^workBits u n j t c)) :
    sendKraus P u n j t c a i l =
      run (sendWord u n j t c) (pairBasis (memoryBits u n) (workBits u n j t c) (i,a))
        (pairBasis (memoryBits u n) (workBits u n j t c) (l,zeroBasis (workBits u n j t c))) := by
  let W := operation u n j t c
  let e := workBits u n j t c
  rw [sendKraus,V19MeasuredGateError.kraus,OwfCommit.InstrumentDilation.discard_slice]
  have col : (exactSend P u n j t c).word.targetColumns = run W.gates * ProverResponseLaw.insert W.blank := by
    change (V19UniformSender.initialized W).targetColumns = _
    unfold V19GateOpening.Initialized.targetColumns
    rw [V19UniformSender.initialized_target]
    rfl
  rw [col,Matrix.mul_apply]
  simp only [ProverResponseLaw.insert,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [operation_blank,sendWord,castWord_entry,pair_index,pair_index,zero_index]
  rfl

/-- The actual appended send word is the registered Kraus slice on every
sender/reference coordinate, before any observer is evaluated. -/
theorem startupSend_entry (P : BitProtocol) (u : V19UniformSender.Program) (n j : ℕ) (t : Transcript) (c : Message)
    (i : Fin (2^memoryBits u n)) (r : Fin (2^refBits u n)) (a : Fin (2^workBits u n j t c)) :
    run (startupSend u n j t c)
        (pairBasis (startupQubits u n) (workBits u n j t c) (pairBasis (memoryBits u n) (refBits u n) (i,r),a))
        (zeroBasis (startupQubits u n+workBits u n j t c)) =
      ∑ l : Fin (2^memoryBits u n), sendKraus P u n j t c a i l *
        startupVector (registered P u n).initial (finProdFinEquiv (l,r)) := by
  let p := memoryBits u n
  let s := refBits u n
  let e := workBits u n j t c
  let U := routeWord p s e (sendWord u n j t c)
  let out := pairBasis (p+s) e (pairBasis p s (i,r),a)
  rw [startupSend,run_append,Matrix.mul_apply,← (pairBasis (p+s) e).sum_comp,Fintype.sum_prod_type]
  have store : (∑ l : Fin (2^(p+s)), ∑ z : Fin (2^e),
      run U out (pairBasis (p+s) e (l,z)) *
        run (padWord e (uniformWord u n)) (pairBasis (p+s) e (l,z)) (zeroBasis (p+s+e))) =
      ∑ l : Fin (2^(p+s)), run U out (pairBasis (p+s) e (l,zeroBasis e)) *
        run (uniformWord u n) l (zeroBasis (p+s)) := by
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.sum_eq_single (zeroBasis e)]
    · rw [initialized_column,ite_eq_left rfl]
    · intro z _ ne
      rw [initialized_column,ite_eq_right ne,mul_zero]
    · simp
  change (∑ l : Fin (2^(p+s)), ∑ z : Fin (2^e), run U out (pairBasis (p+s) e (l,z)) *
    run (padWord e (uniformWord u n)) (pairBasis (p+s) e (l,z)) (zeroBasis (p+s+e))) = _
  rw [store]
  rw [← (pairBasis p s).sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_eq_single r]
  · have h := run_route_entry p s e (sendWord u n j t c) i l r r a (zeroBasis e)
    change run U out (pairBasis (p+s) e (pairBasis p s (l,r),zeroBasis e)) * _ = _
    rw [show run U out _ = _ from h,ite_eq_left rfl,← sendKraus_entry,uniformWord_column P,pair_index]
    rfl
  · intro z _ ne
    have h := run_route_entry p s e (sendWord u n j t c) i l r z a (zeroBasis e)
    change run U out (pairBasis (p+s) e (pairBasis p s (l,z),zeroBasis e)) * _ = 0
    rw [show run U out _ = _ from h,ite_eq_right (Ne.symm ne),zero_mul]
  · simp

/-- Project only the fresh work register onto raw send outcome `a`. The
startup reference remains in the conditioned, unnormalized vector. -/
def startupSendSlice (u : V19UniformSender.Program) (n j : ℕ) (t : Transcript) (c : Message)
    (a : Fin (2^workBits u n j t c)) : OpeningSpace (2^memoryBits u n * 2^refBits u n) :=
  WithLp.toLp 2 fun x => run (startupSend u n j t c)
    (pairBasis (startupQubits u n) (workBits u n j t c)
      (pairBasis (memoryBits u n) (refBits u n) (finProdFinEquiv.symm x),a))
    (zeroBasis (startupQubits u n+workBits u n j t c))

open private OwfCommit.V19CHVSourceInput.extended_entry from V19CHVSourceInput
open private OwfCommit.V19CHVRegisteredStartup.lifted_reduced from V19CHVRegisteredStartup

theorem startupSendSlice_eq (P : BitProtocol) (u : V19UniformSender.Program) (n j : ℕ) (t : Transcript) (c : Message)
    (a : Fin (2^workBits u n j t c)) :
    startupSendSlice u n j t c a = clm (extend (2^refBits u n) (sendKraus P u n j t c a))
      (startupVector (registered P u n).initial) := by
  apply (WithLp.equiv ..).injective
  funext x
  obtain ⟨⟨i,r⟩,rfl⟩ := (finProdFinEquiv : Fin (2^memoryBits u n) × Fin (2^refBits u n) ≃
    Fin (2^memoryBits u n * 2^refBits u n)).surjective x
  change run (startupSend u n j t c) (pairBasis (startupQubits u n) (workBits u n j t c)
    (pairBasis (memoryBits u n) (refBits u n) (finProdFinEquiv.symm (finProdFinEquiv (i,r))),a)) _ =
    (clm (extend (2^refBits u n) (sendKraus P u n j t c a)) (startupVector (registered P u n).initial))
      (finProdFinEquiv (i,r))
  rw [Equiv.symm_apply_apply,startupSend_entry P,OwfCommit.V19CHVSourceInput.extended_entry]
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.one_apply,
    mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rfl

/-- At a fixed outcome, tracing the old startup reference gives exactly the
unnormalized branch of the sender's registered action, including aborts. -/
theorem startupSend_branch (P : BitProtocol) (u : V19UniformSender.Program) (n j : ℕ) (t : Transcript) (c : Message)
    (a : Fin (2^workBits u n j t c)) :
    SourceRootReadout.reduced (PurifiedReadoutLaw.pureDensity (startupSendSlice u n j t c a)) =
      ((V19UniformSender.interpreter.circuit P u n).send j t c).branch
        (V19UniformSender.interpreter.circuit P u n).initial a := by
  rw [startupSendSlice_eq P,OwfCommit.V19CHVRegisteredStartup.lifted_reduced,sender_reduced]
  change _ = (exactSend P u n j t c).actual.branch (V19UniformSender.interpreter.circuit P u n).initial a
  simp [V19GateOpening.Send.actual,V19MeasuredGateError.action,Action.branch,sendKraus]
  rfl

theorem startupSendWithBanks_entry (u : V19UniformSender.Program) (n j : ℕ) (t : Transcript) (c : Message)
    (banks : ℕ) (i : Fin (2^(startupQubits u n+workBits u n j t c))) (q : Fin (2^banks)) :
    run (startupSendWithBanks u n j t c banks) (pairBasis _ banks (i,q))
        (zeroBasis (startupQubits u n+workBits u n j t c+banks)) =
      if q = zeroBasis banks then run (startupSend u n j t c) i (zeroBasis _) else 0 :=
  initialized_column banks (startupSend u n j t c) i q

open V19CHVStartupRoutingObservation

/-- Measure only the fresh work coordinates of the actually executed word. -/
def startupSendOutcomes (u : V19UniformSender.Program) (n j : ℕ) (t : Transcript) (c : Message) :
    PMF (Fin (2^workBits u n j t c)) :=
  (born (startupSend u n j t c)).map (fun x => ((pairBasis (startupQubits u n) (workBits u n j t c)).symm x).2)

theorem startupSend_outcomes (P : BitProtocol) (u : V19UniformSender.Program) (n j : ℕ)
    (t : Transcript) (c : Message) : startupSendOutcomes u n j t c =
      ((V19UniformSender.interpreter.circuit P u n).send j t c).outcomeLaw
        (V19UniformSender.interpreter.circuit P u n).initial := by
  let p := memoryBits u n
  let r := refBits u n
  let e := workBits u n j t c
  ext a
  rw [startupSendOutcomes,environmentBorn_apply,Action.outcomeLaw,PMF.ofFintype_apply,Action.weight]
  rw [← startupSend_branch P, reducedPure_trace_entries, ← (pairBasis p r).sum_comp,Fintype.sum_prod_type]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))]
  apply Finset.sum_congr rfl
  intro i _
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _)]
  apply Finset.sum_congr rfl
  intro z _
  change ENNReal.ofReal (‖run (startupSend u n j t c) (pairBasis (p+r) e (pairBasis p r (i,z),a)) _‖^2) =
    ENNReal.ofReal (‖run (startupSend u n j t c) (pairBasis (p+r) e
      (pairBasis p r (finProdFinEquiv.symm (finProdFinEquiv (i,z))),a)) _‖^2)
  rw [Equiv.symm_apply_apply]

/-- Apply the actual registered observer to the measured work value. -/
theorem startupSend_reports (P : BitProtocol) (u : V19UniformSender.Program) (n j : ℕ)
    (t : Transcript) (c : Message) :
    (startupSendOutcomes u n j t c).map (((V19UniformSender.interpreter.circuit P u n).send j t c).report) =
      ((((V19UniformSender.interpreter.circuit P u n).send j t c).run
        (V19UniformSender.interpreter.circuit P u n).initial).map (Option.map fun (m,ctrl,_) => (m,ctrl))) := by
  rw [startupSend_outcomes P,Action.run,PMF.map_comp]
  apply congrArg (PMF.map · _)
  funext a
  change _ = (((V19UniformSender.interpreter.circuit P u n).send j t c).report a |>.map (fun (m,ctrl) =>
    (m,ctrl,((V19UniformSender.interpreter.circuit P u n).send j t c).posterior
      (V19UniformSender.interpreter.circuit P u n).initial a))).map (fun (m,ctrl,_) => (m,ctrl))
  rw [Option.map_map]
  cases ((V19UniformSender.interpreter.circuit P u n).send j t c).report a <;> rfl

section Native

open V19PublicKey V19CHVStartupRoutingNative
open private OwfCommit.V19CHVRegisteredStartup.scheduled from V19CHVRegisteredStartup

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (u : V19UniformSender.Program) (sign : Bool) (k n : ℕ)
  (normal : (V19Grid.schedule I.wire f).normal n = true)
  (reflection : V19NativeCHVCompiler.Reflection (I := I) (f := f) V19UniformSender.interpreter u)

private abbrev params :=
  V19NativeCHVCompiler.interpreterSender V19UniformSender.interpreter u sign k reflection n normal

private abbrev nativeRecorder (b : ℕ) :=
  (OwfCommit.V19CHVRegisteredStartup.scheduled (params I f u sign k n normal reflection) b).recorder

/-- The executable branch is the sender component of the scheduled CHV
recorder's branch at its true native start, after discarding the spectators. -/
theorem native_startupSend_branch (b j : ℕ) (t : Transcript) (c : Message) (a : Fin (2^workBits u n j t c)) :
    SourceRootReadout.reduced (PurifiedReadoutLaw.pureDensity (startupSendSlice u n j t c a)) =
      (rootLayout (params I f u sign k n normal reflection)).reduce
        ((sourceLayout (params I f u sign k n normal reflection) b).reduce
          (((nativeRecorder I f u sign k n normal reflection b).circuit.send j t c).branch
            (nativeRecorder I f u sign k n normal reflection b).circuit.initial a)) := by
  rw [startupSend_branch (V19PublicTheorem.protocol I.wire f)]
  have same := send_branch (params I f u sign k n normal reflection) b j t c
    (nativeRecorder I f u sign k n normal reflection b).circuit.initial a
  rw [initial_reduce] at same
  exact same.symm

/-- The full native branch can also be reconstructed by restoring the same
blank-bank addresses, without a probabilistic coupling or renormalization. -/
theorem native_startupSend_embedded (b j : ℕ) (t : Transcript) (c : Message) (a : Fin (2^workBits u n j t c)) :
    initializedBranch (params I f u sign k n normal reflection) b
      (SourceRootReadout.reduced (PurifiedReadoutLaw.pureDensity (startupSendSlice u n j t c a))) =
      ((nativeRecorder I f u sign k n normal reflection b).circuit.send j t c).branch
        (nativeRecorder I f u sign k n normal reflection b).circuit.initial a := by
  rw [startupSend_branch (V19PublicTheorem.protocol I.wire f)]
  exact (initial_send_embedded (params I f u sign k n normal reflection) b j t c a).symm

end Native

end
end OwfCommit.V19CHVStartupRouting
