import OwfCommit.Arguments.Implementation.Jobs

/-! Install all first and terminal instructions in one pair of finite gate and observer machines. -/
namespace OwfCommit.ArgumentImplementationTable

open ClassicalInteraction
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine Result)
open HonestImplementationBits (len)
open WordAlgorithmSum (numEq)
open NPRowCodec (encodeNat encodeTranscript)
open RoundInputCodeBinary (encoded number_of_repr)
open WordAlgorithmScan (wrap project scan)
open GraphWire (frame encodeVector)
open ArgumentImplementationFields ArgumentImplementationQuery
open SharedOpeningProgram (Hardware guarded)
open SharedOpening (observe decodeReport)
open WordAlgorithmTotal (output)
open SenderMachine (memory width Query)
open ArgumentImplementationDispatch (Tag eitherFits)
open WordAlgorithmPredicate (branch Checks)
open WordAlgorithmEqual (words)
open ArgumentImplementationInstall (guard_observe eval_output)
open ArgumentImplementationCode (Boot Last payload)
open ArgumentImplementationBuilt (FirstReady LastReady seen)
open ArgumentImplementationSelect (Job)
open GateStream (unary)
open ArgumentImplementationInstall (label_length)
open ArgumentImplementationJobs
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

open private OwfCommit.SenderMachine.Query.payload from OwfCommit.Model.SenderMachine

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
    simpa [WritesBoot.send,attach,Query.encode,OwfCommit.SenderMachine.Query.payload,
      Tag.bits,zero,fence,List.append_assoc] using h
  · intro i
    apply guard_observe
    have h := B ⟨x,i⟩
    have zero : encodeNat 0 = [false] := rfl
    simpa [WritesBoot.reply,attach,Query.encode,OwfCommit.SenderMachine.Query.payload,
      Tag.bits,zero,fence,List.append_assoc] using h
  · exact eval_output (P y)
  · exact eval_output (R y)
  · intro i
    exact guard_observe (E ⟨y,i⟩)
  · intro i
    exact guard_observe (L ⟨y,i⟩)

end OwfCommit.ArgumentImplementationTable
