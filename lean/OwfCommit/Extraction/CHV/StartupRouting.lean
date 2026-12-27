import OwfCommit.Extraction.CHV.StartupPadding
import OwfCommit.Extraction.CHV.StartupRoutingWires
import OwfCommit.Extraction.CHV.StartupRoutingNative
import OwfCommit.Extraction.CHV.StartupRoutingObservation
import OwfCommit.Protocol.Traffic.CanonicalFlagCoordinates

/-! Execute a registered sender operation after the original fixed startup.
The active wires are the original sender and a fresh measured environment.
The startup's purifying reference and the other CHV banks are spectators. -/
namespace OwfCommit.CHVStartupRouting

open ClassicalInteraction Matrix NativeSenderOpening ProverInstruments RewindCircuit SimulatorCost
open GateOpening FiniteFlagPhase UniformInverter CHVRegisteredStartup
open CHVStartupWirePadding CHVStartupRoutingWires
open scoped Classical ENNReal

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 1900

private abbrev memoryBits (u : SenderMachine.Program) (n : ℕ) := SenderMachine.width u n
private abbrev refBits (u : SenderMachine.Program) (n : ℕ) := (SenderMachine.source u n).word.env

private abbrev operation (u : SenderMachine.Program) (n j : ℕ) (t : Transcript) (c : Message) :=
  (SenderMachine.operation u n (.send n j t c)).1

abbrev workBits (u : SenderMachine.Program) (n j : ℕ) (t : Transcript) (c : Message) :=
  (operation u n j t c).env

private def castWord {a b : ℕ} (h : a = b) (W : List (Step FiniteGateSet.gates a)) :
    List (Step FiniteGateSet.gates b) := h ▸ W

private theorem castWord_length {a b : ℕ} (h : a = b) (W : List (Step FiniteGateSet.gates a)) :
    (castWord h W).length = W.length := by subst b; rfl

/-- The original parsed send word in the register order sender | fresh work. -/
def sendWord (u : SenderMachine.Program) (n j : ℕ) (t : Transcript) (c : Message) :
    WireWord (memoryBits u n+workBits u n j t c) :=
  castWord (Nat.pow_add 2 _ _).symm (operation u n j t c).gates

/-- Readdress the send on sender | startup reference | fresh work. The two
parts are both literal opcode words emitted by the original interpreter. -/
def startupSend (u : SenderMachine.Program) (n j : ℕ) (t : Transcript) (c : Message) :
    WireWord (startupQubits u n+workBits u n j t c) :=
  padWord (workBits u n j t c) (uniformWord u n) ++
    routeWord (memoryBits u n) (refBits u n) (workBits u n j t c) (sendWord u n j t c)

/-- The other source/root registers can be added as arbitrary extra wires. -/
def startupSendWithBanks (u : SenderMachine.Program) (n j : ℕ) (t : Transcript) (c : Message) (banks : ℕ) :
    WireWord (startupQubits u n+workBits u n j t c+banks) :=
  padWord banks (startupSend u n j t c)

theorem startupSendWithBanks_length (u : SenderMachine.Program) (n j : ℕ) (t : Transcript) (c : Message)
    (banks : ℕ) : (startupSendWithBanks u n j t c banks).length ≤ 2*u.gates.fuel n := by
  rw [startupSendWithBanks,padWord_length,startupSend,List.length_append,padWord_length,routeWord_length,
    sendWord,castWord_length,two_mul]
  exact Nat.add_le_add (uniformWord_length u n)
    ((Nat.le_add_left _ _).trans (SenderMachine.operation_size u n (.send n j t c)))

theorem startupSendWithBanks_polynomial (u : SenderMachine.Program) :
    ∃ C k : ℕ, ∀ n j t c banks, (startupSendWithBanks u n j t c banks).length ≤ C*(n+1)^k := by
  refine ⟨2*u.gates.coefficient,u.gates.degree,?_⟩
  intro n j t c banks
  simpa only [UniformWordMachine.Machine.fuel,Nat.mul_assoc] using
    startupSendWithBanks_length u n j t c banks

noncomputable section

private theorem pair_index (p e : ℕ) (i : Fin (2^p)) (a : Fin (2^e)) :
    pairBasis p e (i,a) = Fin.cast (Nat.pow_add 2 p e).symm (finProdFinEquiv (i,a)) := by
  apply Fin.ext
  rw [pairBasis_apply,CanonicalFlagCoordinates.basis_append_val,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  change i.val*2^e+a.val = a.val+2^e*i.val
  ring

open private OwfCommit.SZKPhaseLayout.binary_zero from OwfCommit.Simulation.Implementation.PhaseLayout

private theorem zero_index (p : ℕ) : zeroBasis p = 0 := by
  change (NPFastBinary.binary p) (fun _ => false) = 0
  rw [NPFastBinary.binary_eq]
  exact OwfCommit.SZKPhaseLayout.binary_zero p

open private OwfCommit.SharedOpeningProgram.noGate OwfCommit.SharedOpeningProgram.fromBlock
  from OwfCommit.Model.SharedOpeningProgram
open private OwfCommit.InstrumentDilation.discard_slice from OwfCommit.Quantum.InstrumentDilation

private theorem cast_blank {d m : ℕ} (same : d = m) (w : SharedOpening.Word d d)
    (blank : ∀ i, w.blank i = finProdFinEquiv (i,0)) (i : Fin m) :
    (same ▸ w : SharedOpening.Word m m).blank i = finProdFinEquiv (i,0) := by
  subst m
  exact blank i

private theorem adaptive_blank (u : SenderMachine.Program) (n d : ℕ) (query : Message)
    {w : SharedOpening.Word d d} (loaded : SharedOpeningProgram.adaptive u n d query = some w)
    (i : Fin d) : w.blank i = finProdFinEquiv (i,0) := by
  unfold SharedOpeningProgram.adaptive at loaded
  cases ran : u.gates.run n query with
  | none => simp [ran] at loaded
  | some out =>
    cases parsed : GateStream.decode out.output with
    | none => simp [ran,parsed] at loaded
    | some block =>
      by_cases dim : 2^Nat.clog 2 d = d
      · by_cases fit : Nat.clog 2 d ≤ block.qubits
        · simp [ran,parsed,dim,fit] at loaded
          subst w
          exact cast_blank dim _ (fun _ => rfl) i
        · simp [ran,parsed,dim,fit] at loaded
      · simp [ran,dim] at loaded

private theorem operation_blank (u : SenderMachine.Program) (n j : ℕ) (t : Transcript) (c : Message)
    (i : Fin (2^memoryBits u n)) : (operation u n j t c).blank i = finProdFinEquiv (i,0) := by
  unfold operation SenderMachine.operation
  split
  · rename_i w loaded
    exact adaptive_blank u n (SenderMachine.memory u n) _ loaded i
  · rfl

private theorem castWord_entry {a b : ℕ} (h : a = b) (w : List (Step FiniteGateSet.gates a)) (i j : Fin b) :
    run (castWord h w) i j = run w (Fin.cast h.symm i) (Fin.cast h.symm j) := by subst b; rfl

private abbrev registered (P : BitProtocol) (u : SenderMachine.Program) (n : ℕ) :=
  SenderMachine.registered P u n

private abbrev exactSend (P : BitProtocol) (u : SenderMachine.Program) (n j : ℕ) (t : Transcript) (c : Message) :=
  (registered P u n).send j t c

def sendKraus (P : BitProtocol) (u : SenderMachine.Program) (n j : ℕ) (t : Transcript) (c : Message)
    (a : Fin (2^workBits u n j t c)) : Operator (2^memoryBits u n) :=
  MeasuredGateError.kraus _ _ (exactSend P u n j t c).word.targetColumns a

private theorem sendKraus_entry (P : BitProtocol) (u : SenderMachine.Program) (n j : ℕ)
    (t : Transcript) (c : Message) (i l : Fin (2^memoryBits u n)) (a : Fin (2^workBits u n j t c)) :
    sendKraus P u n j t c a i l =
      run (sendWord u n j t c) (pairBasis (memoryBits u n) (workBits u n j t c) (i,a))
        (pairBasis (memoryBits u n) (workBits u n j t c) (l,zeroBasis (workBits u n j t c))) := by
  let W := operation u n j t c
  let e := workBits u n j t c
  rw [sendKraus,MeasuredGateError.kraus,OwfCommit.InstrumentDilation.discard_slice]
  have col : (exactSend P u n j t c).word.targetColumns = run W.gates * ProverResponseLaw.insert W.blank := by
    change (SenderMachine.initialized W).targetColumns = _
    unfold GateOpening.Initialized.targetColumns
    rw [SenderMachine.initialized_target]
    rfl
  rw [col,Matrix.mul_apply]
  simp only [ProverResponseLaw.insert,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [operation_blank,sendWord,castWord_entry,pair_index,pair_index,zero_index]
  rfl

/-- The actual appended send word is the registered Kraus slice on every
sender/reference coordinate, before any observer is evaluated. -/
theorem startupSend_entry (P : BitProtocol) (u : SenderMachine.Program) (n j : ℕ) (t : Transcript) (c : Message)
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
def startupSendSlice (u : SenderMachine.Program) (n j : ℕ) (t : Transcript) (c : Message)
    (a : Fin (2^workBits u n j t c)) : OpeningSpace (2^memoryBits u n * 2^refBits u n) :=
  WithLp.toLp 2 fun x => run (startupSend u n j t c)
    (pairBasis (startupQubits u n) (workBits u n j t c)
      (pairBasis (memoryBits u n) (refBits u n) (finProdFinEquiv.symm x),a))
    (zeroBasis (startupQubits u n+workBits u n j t c))

open private OwfCommit.CHVSourceInput.extended_entry from OwfCommit.Extraction.CHV.SourceInput
open private OwfCommit.CHVRegisteredStartup.lifted_reduced from OwfCommit.Extraction.CHV.RegisteredStartup

theorem startupSendSlice_eq (P : BitProtocol) (u : SenderMachine.Program) (n j : ℕ) (t : Transcript) (c : Message)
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
  rw [Equiv.symm_apply_apply,startupSend_entry P,OwfCommit.CHVSourceInput.extended_entry]
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.one_apply,
    mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rfl

/-- At a fixed outcome, tracing the old startup reference gives exactly the
unnormalized branch of the sender's registered action, including aborts. -/
theorem startupSend_branch (P : BitProtocol) (u : SenderMachine.Program) (n j : ℕ) (t : Transcript) (c : Message)
    (a : Fin (2^workBits u n j t c)) :
    SourceRootReadout.reduced (PurifiedReadoutLaw.pureDensity (startupSendSlice u n j t c a)) =
      ((SenderMachine.interpreter.circuit P u n).send j t c).branch
        (SenderMachine.interpreter.circuit P u n).initial a := by
  rw [startupSendSlice_eq P,OwfCommit.CHVRegisteredStartup.lifted_reduced,sender_reduced]
  change _ = (exactSend P u n j t c).actual.branch (SenderMachine.interpreter.circuit P u n).initial a
  simp [GateOpening.Send.actual,MeasuredGateError.action,Action.branch,sendKraus]
  rfl

theorem startupSendWithBanks_entry (u : SenderMachine.Program) (n j : ℕ) (t : Transcript) (c : Message)
    (banks : ℕ) (i : Fin (2^(startupQubits u n+workBits u n j t c))) (q : Fin (2^banks)) :
    run (startupSendWithBanks u n j t c banks) (pairBasis _ banks (i,q))
        (zeroBasis (startupQubits u n+workBits u n j t c+banks)) =
      if q = zeroBasis banks then run (startupSend u n j t c) i (zeroBasis _) else 0 :=
  initialized_column banks (startupSend u n j t c) i q

open CHVStartupRoutingObservation

/-- Measure only the fresh work coordinates of the actually executed word. -/
def startupSendOutcomes (u : SenderMachine.Program) (n j : ℕ) (t : Transcript) (c : Message) :
    PMF (Fin (2^workBits u n j t c)) :=
  (born (startupSend u n j t c)).map (fun x => ((pairBasis (startupQubits u n) (workBits u n j t c)).symm x).2)

theorem startupSend_outcomes (P : BitProtocol) (u : SenderMachine.Program) (n j : ℕ)
    (t : Transcript) (c : Message) : startupSendOutcomes u n j t c =
      ((SenderMachine.interpreter.circuit P u n).send j t c).outcomeLaw
        (SenderMachine.interpreter.circuit P u n).initial := by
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
theorem startupSend_reports (P : BitProtocol) (u : SenderMachine.Program) (n j : ℕ)
    (t : Transcript) (c : Message) :
    (startupSendOutcomes u n j t c).map (((SenderMachine.interpreter.circuit P u n).send j t c).report) =
      ((((SenderMachine.interpreter.circuit P u n).send j t c).run
        (SenderMachine.interpreter.circuit P u n).initial).map (Option.map fun (m,ctrl,_) => (m,ctrl))) := by
  rw [startupSend_outcomes P,Action.run,PMF.map_comp]
  apply congrArg (PMF.map · _)
  funext a
  change _ = (((SenderMachine.interpreter.circuit P u n).send j t c).report a |>.map (fun (m,ctrl) =>
    (m,ctrl,((SenderMachine.interpreter.circuit P u n).send j t c).posterior
      (SenderMachine.interpreter.circuit P u n).initial a))).map (fun (m,ctrl,_) => (m,ctrl))
  rw [Option.map_map]
  cases ((SenderMachine.interpreter.circuit P u n).send j t c).report a <;> rfl

section Native

open PublicHashKey CHVStartupRoutingNative
open private OwfCommit.CHVRegisteredStartup.scheduled from OwfCommit.Extraction.CHV.RegisteredStartup

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (u : SenderMachine.Program) (sign : Bool) (k n : ℕ)
  (normal : (ProtocolGrid.schedule I.wire f).normal n = true)
  (reflection : NativeCHVCompiler.Reflection (I := I) (f := f) SenderMachine.interpreter u)

private abbrev params :=
  NativeCHVCompiler.interpreterSender SenderMachine.interpreter u sign k reflection n normal

private abbrev nativeRecorder (b : ℕ) :=
  (OwfCommit.CHVRegisteredStartup.scheduled (params I f u sign k n normal reflection) b).recorder

/-- The executable branch is the sender component of the scheduled CHV
recorder's branch at its true native start, after discarding the spectators. -/
theorem native_startupSend_branch (b j : ℕ) (t : Transcript) (c : Message) (a : Fin (2^workBits u n j t c)) :
    SourceRootReadout.reduced (PurifiedReadoutLaw.pureDensity (startupSendSlice u n j t c a)) =
      (rootLayout (params I f u sign k n normal reflection)).reduce
        ((sourceLayout (params I f u sign k n normal reflection) b).reduce
          (((nativeRecorder I f u sign k n normal reflection b).circuit.send j t c).branch
            (nativeRecorder I f u sign k n normal reflection b).circuit.initial a)) := by
  rw [startupSend_branch (PublicTheorem.protocol I.wire f)]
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
  rw [startupSend_branch (PublicTheorem.protocol I.wire f)]
  exact (initial_send_embedded (params I f u sign k n normal reflection) b j t c a).symm

end Native

end
end OwfCommit.CHVStartupRouting
