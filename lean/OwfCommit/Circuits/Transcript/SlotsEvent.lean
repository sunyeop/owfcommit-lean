import OwfCommit.Transcripts.Encoding.Processor

/-!
# Total packet readout for arbitrary physical slot contents

An indexed reply can contain a noncanonical tag, nonunary edge data,
or unused payloads. Interpret every field just as the processor does,
then emit the canonical encoding of that event. This also models registers
that have never been produced by a successful execution.
-/
namespace OwfCommit.TranscriptCircuit

open TranscriptBridge (Event)
open TranscriptBuffer (Processor Fields fields packet readAnswer unslot encode)
open TranscriptBuffer.Program (Ready unslot_word)
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmJoin (digits number)
open WordAlgorithmRelease (literal)
open WordAlgorithmBit (uniformBits)
open HonestImplementationBits (len)
open WordAlgorithmPredicate (iteWord)
open WordAlgorithmEqual (words)
open WordAlgorithmSlice (take drop)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 2200

private theorem event_eq (f : Fields) :
    packet f.event =
      if f.tag = [false,false,false] then packet (.exchange f.edge.length f.input none)
      else if f.tag = [false,false,true] then packet (.exchange f.edge.length f.input (some f.reply))
      else if f.tag = [false,true,false] then packet (.challenge none)
      else if f.tag = [false,true,true] then packet (.challenge (some false))
      else if f.tag = [true,false,false] then packet (.challenge (some true))
      else if f.tag = [true,false,true] then packet (.deliver f.input)
      else packet .abort := by
  obtain ⟨t,e,i,r⟩ := f
  rcases t with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,t⟩⟩⟩⟩
  · rfl
  · cases a <;> rfl
  · cases a <;> cases b <;> rfl
  · cases a <;> cases b <;> cases c <;> rfl
  · cases a <;> cases b <;> cases c <;> rfl

variable {X : Type} {r B : X → ℕ} {u v : X → Message} {f : X → Fields}

theorem packet_computes (F : Fits r u) (A : Ready r u f) :
    Computes r u (fun x => packet (f x).event) := by
  have E := uniformBits F (len F A.edge) true
  have N := literal F []
  have S : Ready r u (fun x => fields (.exchange (f x).edge.length (f x).input none)) :=
    ⟨literal F [false,false,false],E,A.input,N⟩
  have T : Ready r u
      (fun x => fields (.exchange (f x).edge.length (f x).input (some (f x).reply))) :=
    ⟨literal F [false,false,true],E,A.input,A.reply⟩
  have D : Ready r u (fun x => fields (.deliver (f x).input)) :=
    ⟨literal F [true,false,true],N,A.input,N⟩
  have test := fun t : Message => words F A.tag (literal F t)
  have out := iteWord F (test [false,false,false]) (S.encode F)
    (iteWord F (test [false,false,true]) (T.encode F)
    (iteWord F (test [false,true,false]) (literal F (packet (.challenge none)))
    (iteWord F (test [false,true,true]) (literal F (packet (.challenge (some false))))
    (iteWord F (test [true,false,false]) (literal F (packet (.challenge (some true))))
    (iteWord F (test [true,false,true]) (D.encode F) (literal F (packet .abort)))))))
  exact out.output fun x => (event_eq (f x)).symm

/-- Both the overflow reply and the empty reply contribute no packet. -/
def answerWord (B : ℕ) (w : Message) : Message := encode (readAnswer B w).join.toList

theorem answerWord_eq (B : ℕ) (w : Message) :
    answerWord B w = if w.take 2 = [false,true] then packet (unslot B (w.drop 2)).event
      else [] := by
  rcases w with _ | ⟨a,_ | ⟨b,t⟩⟩
  · rfl
  · cases a <;> rfl
  · cases a <;> cases b <;> cases t <;> simp [answerWord,readAnswer,encode]

theorem answerWord_computes (F : Fits r u) (D : Computes r u (digits B)) (V : Computes r u v) :
    Computes r u (fun x => answerWord (B x) (v x)) := by
  have test := words F (take F V (number F 2)) (literal F [false,true])
  have A := unslot_word F D (drop F V (number F 2))
  exact (iteWord F test (packet_computes F A) (literal F [])).output
    fun _ => (answerWord_eq ..).symm

end OwfCommit.TranscriptCircuit
