import V19BridgeProofJobs

/-! Install all first and terminal instructions in one pair of finite gate and observer machines. -/
namespace OwfCommit.V19BridgeProofTable

open ClassicalInteraction
open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine Result)
open V19HonestProofBits (len)
open V19RoutineProofSum (numEq)
open V19NPRowCodec (encodeNat encodeTranscript)
open V19RoundProofBinary (encoded number_of_repr)
open V19RoutineProofScan (wrap project scan)
open GraphWire (frame encodeVector)
open V19BridgeProofFields V19BridgeProofQuery
open V19SharedOpeningProgram (Hardware guarded)
open V19SharedOpening (observe decodeReport)
open V19RoutineProofTotal (output)
open V19UniformSender (memory width Query)
open V19BridgeProofDispatch (Tag eitherFits)
open V19RoutineProofPredicate (branch Checks)
open V19RoutineProofEqual (words)
open V19BridgeProofInstall (guard_observe eval_output)
open V19BridgeProofCode (Boot Last payload)
open V19BridgeProofBuilt (FirstReady LastReady seen)
open V19BridgeProofSelect (Job)
open V19GateStream (unary)
open V19BridgeProofInstall (label_length)
open V19BridgeProofJobs
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

open private OwfCommit.V19UniformSender.Query.payload from V19UniformSender

theorem controller {X Y : Type} {m p : X → ℕ} {b : ∀ x, Boot (p x)}
    {n q : Y → ℕ} {t : Y → Transcript} {c : Y → Word} {z : ∀ y, Last (q y)}
    (a : WritesBoot m b) (d : WritesLast n t c z) (input : Fits n (gateBytes n t c)) :
    ∃ A : Hardware, (∀ x, FirstReady A (m x) (b x)) ∧
      (∀ y, LastReady A (n y) (t y) (c y) (z y)) := by
  obtain ⟨G,S,F,P,R⟩ := Job.gates a.seed a.send (d.prepare input) (d.distinguish input)
  obtain ⟨O,B,E,L⟩ := Job.observer a.reply (d.report input) (d.classify input)
  refine ⟨⟨G,O⟩,fun x => ⟨eval_output (S x),?_,?_⟩,fun y => ⟨?_,?_,?_,?_⟩⟩
  · apply eval_output
    have h := F x
    have zero : encodeNat 0 = [false] := rfl
    simpa [WritesBoot.send,attach,Query.encode,OwfCommit.V19UniformSender.Query.payload,
      Tag.bits,zero,fence,List.append_assoc] using h
  · intro i
    apply guard_observe
    have h := B ⟨x,i⟩
    have zero : encodeNat 0 = [false] := rfl
    simpa [WritesBoot.reply,attach,Query.encode,OwfCommit.V19UniformSender.Query.payload,
      Tag.bits,zero,fence,List.append_assoc] using h
  · exact eval_output (P y)
  · exact eval_output (R y)
  · intro i
    exact guard_observe (E ⟨y,i⟩)
  · intro i
    exact guard_observe (L ⟨y,i⟩)

end OwfCommit.V19BridgeProofTable
