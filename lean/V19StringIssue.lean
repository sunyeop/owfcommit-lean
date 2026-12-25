import V19StringModel
import V19BridgeProofReserve

/-! Computing the padded string index width and issuing one measured
sender call from the current transcript, control and observation tape. -/

namespace OwfCommit.V19String

open V19StackProofCode V19StackProofUnary V19RoutineProofCalc V19RoutineProofGrowth
open V19RoutineProofJoin (digits plus number size)
open V19RoutineProofSlice (joinWords)
open V19RoutineProofSum (numEq logTwo)
open V19BootProofTape (Tape)
open V19BootProofRepeat (Info)
open V19BootProofScript (History readout)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 2000

/-- Run a unary generator on a security parameter computed from the input. -/
theorem Generated.get {m : ℕ → ℕ} (g : Generated m)
    {X : Type} {r n : X → ℕ} {u : X → Word}
    (F : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun i => m (n i)) :=
  (V19DecodeProofField.unary F N).seq ((g.restrict n).raise (size F N))

/-- Decode the forward gate stream and use its environment width to read
the measured output. The sender reports both a message and new control. -/
theorem issue_info {P : BitProtocol} {m : ℕ → ℕ} {A : Sender m} (a : Uniform A)
    {X : Type} {r n : X → ℕ} {u c : X → Word} {t : X → Transcript}
    {h : ∀ i, History (space P A (n i))}
    (Q : Request r u n t c) (H : Tape r u h) :
    Info r u (fun _ z => joinWords z.1 z.2) (fun i => issue P A (n i) (t i) (c i)) h := by
  let B := fun i => A.send (n i) (t i) (c i)
  have fields := V19DecodeProofBlock.typed Q.fit (a.send Q)
    (b := fun i => (B i).description) (fun _ => V19GateStream.decode_encode _)
  have W := a.width.get Q.fit Q.security
  have E : Computes r u (digits fun i => (B i).env) :=
    numEq (V19RoutineProofSub.minus Q.fit fields.qubits W) (fun _ => Nat.add_sub_cancel_left _ _)
  have report := a.report (fun i => readout (B i).env (h i)) Q (H.read Q.fit E)
  refine ⟨?_, V19RoutineProofSlice.join Q.fit report.1 report.2⟩
  apply fields.forward.output
  intro i
  exact congrArg (V19RoutineProofSequence.serial V19GateStream.encodeStep)
    (V19BridgeProofReserve.raw (B i)).symm

/-- The fair index has width ⌈log₂(m+1)⌉, including at the empty string. -/
theorem bits_code {m : ℕ → ℕ} (g : Generated m) : Generated (fun n => bits (m n)) := by
  have F : Fits id V19GateStream.unary := V19BridgeProofJobs.unary_room id
  exact logTwo F (plus F g (number F 1))

end OwfCommit.V19String
