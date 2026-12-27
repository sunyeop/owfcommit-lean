import OwfCommit.Arguments.Implementation.Code

/-! Relate compiled outputs on self-delimiting requests to the measured first-call law and the final opening test. -/
namespace OwfCommit.ArgumentImplementationBuilt

open ClassicalInteraction NativeSenderOpening
open StackProgramCode (Word)
open NPRowCodec (encodeNat encodeTranscript)
open SharedOpeningProgram (Hardware adaptive adaptivePhysical guarded sourcePhysical SourceWord)
open SharedOpening (report observe decodeReport)
open SenderMachine (memory width initialized initializeSource)
open ArgumentImplementationFields ArgumentImplementationQuery
open OpeningLiveSend (graphQuery encode)
open WordAlgorithmTotal (output)
open ArgumentImplementationObserve (request native op answer)
open ArgumentImplementationDispatch (Outside)
open ArgumentImplementationInstall (Installed Call Readback)
open GateOpening (Read Send inputBlank)
open FiniteGateSet (gates)
open SenderMachine (Query)
open SharedOpeningProgram (guarded_false)
open ProverInstruments (State Action)
noncomputable section
open ArgumentImplementationCode
open ArgumentImplementationPhysical (select circuit action record readout response label)
open ArgumentImplementationOutside (terminal)
open ArgumentImplementationBlock (admitted)
open GateStream (unary)
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2200

variable {A : Hardware} {n p : ℕ} {t : Transcript} {c : Word} {F : Boot p} {Z : Last p}

def seen (A : Hardware) (n : ℕ) (q : Query) (i : ℕ) :=
  (observe (guarded A.observer) n (true::(q.encode ++ encodeNat i))).val

structure FirstReady (A : Hardware) (n : ℕ) (F : Boot p) : Prop where
  source : output (A.gates.run n (Query.source n).encode) = unary p ++ F.seed.encode
  first : output (A.gates.run n (Query.send n 0 [] []).encode) = F.first.encode
  report : ∀ i : Fin (2^F.first.env), seen A n (.send n 0 [] []) i.val = F.reply i

structure LastReady (A : Hardware) (n : ℕ) (t : Transcript) (c : Word) (Z : Last p) : Prop where
  prep : output (A.gates.run n (Query.prepare n t c).encode) = Z.prepare.encode
  read : output (A.gates.run n (Query.read n t c).encode) = Z.read.encode
  bit : ∀ i : Fin (2^Z.read.env), seen A n (.read n t c) i.val = [Z.reply i]
  classify : ∀ i : Fin (2^p), seen A n (.label n t c) i.val = Z.label i

theorem load {q : Query} {B : Block p} (h : output (A.gates.run n q.encode) = B.encode) :
    select A n (2^p) q = (B.word,true::q.encode) := by
  unfold select
  rw [admitted p B.env B.steps h]
  rfl

theorem FirstReady.allocate (b : FirstReady A n F) :
    sourcePhysical A n = ⟨p,F.seed.word⟩ :=
  ArgumentImplementationBlock.source p F.seed.env F.seed.steps b.source

theorem FirstReady.run (b : FirstReady A n F) :
    let C := circuit A n ⟨p,F.seed.word⟩
    (C.send 0 [] []).run C.initial = F.run := by
  change (action A n (select A n (2^p) (.send n 0 [] []))).run F.seed.initial = _
  rw [load b.first,record]
  have same : (fun i : Fin (2^F.first.env) => decodeReport
      (response A n (F.first.word,true::(Query.send n 0 [] []).encode) i)) =
      (fun i => decodeReport (F.reply i)) := funext fun i => congrArg decodeReport (b.report i)
  exact congrArg (fun g => (F.first.word.record g).run F.seed.initial) same

theorem LastReady.run (b : LastReady A n t c Z) (ρ : State (2^p)) :
    terminal A n (2^p) t c ρ = Z.test t ρ := by
  have eval : readout A n (select A n (2^p) (.read n t c)) = Z.read.read Z.reply := by
    rw [load b.read,readout]
    have same : (fun i : Fin (2^Z.read.env) =>
        (response A n (Z.read.word,true::(Query.read n t c).encode) i).headD false) = Z.reply :=
      funext fun i => congrArg (fun w : Word => w.headD false) (b.bit i)
    exact congrArg Z.read.read same
  have same : (fun i : Fin (2^p) => label A n t c i.val) = Z.label := funext b.classify
  rw [terminal,load b.prep,eval,same]
  rfl

end
end OwfCommit.ArgumentImplementationBuilt
