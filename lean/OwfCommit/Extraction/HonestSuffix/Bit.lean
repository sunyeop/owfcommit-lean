import OwfCommit.Opening.SenderCircuit.Law
import OwfCommit.Extraction.CHV.WireOracle

/-! A pivot consists of two registered sends. The second runs only
after an empty prompt accepted by the public transcript check. -/
namespace OwfCommit.HonestSuffixBit

open ClassicalInteraction NativeSenderOpening
open MeasuredProgramPlan (Plan Bounded)
open ResponseSamplerLocal (bind map constant bounded_bind bounded_constant bounded_map)
open ResponseSamplerLink (Relation Live)
open HeavyParentInstrument (Program)
open CHVWireOracle (Coordinate)
open private OwfCommit.CHVWireOracle.bitReport from OwfCommit.Extraction.CHV.WireOracle
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

abbrev Coord (U : Type) := Transcript × U
abbrev Sent (U : Type) := Message × U
abbrev Send (U : Type) (p k : ℕ) :=
  ℕ → Transcript → U → Plan (Option (Sent U)) (2^p) k

variable {U : Type} {p k : ℕ} (S : Send U p k) (guard : Transcript → Bool)

def single (m : Message) := m.length == 1

def relay (t : Transcript) (word : Message) (shape : Message → Bool) (a : Option (Sent U)) :
    Option (Message × Coord U) :=
  a.bind fun (m,c) =>
    let u := t ++ [(m,word)]
    if shape m && guard u then some (m,u,c) else none

def answer : Option (Message × Coord U) → Option (Bool × Coord U)
  | some ([b],q) => some (b,q)
  | _ => none

def exchange (j : ℕ) (q : Coord U) (word : Message) (shape : Message → Bool) :=
  map (S j q.1 q.2) (relay guard q.1 word shape)

def after (j : ℕ) : Option (Message × Coord U) → Plan (Option (Message × Coord U)) (2^p) k
  | none => constant none
  | some (_,q) => exchange S guard (j+1) q [] single

def pivot (j : ℕ) (q : Coord U) (row : Message) :=
  bind (exchange S guard j q row List.isEmpty) 1 (after S guard j)

def bit (offset pos : ℕ) (q : Coord U) (row : Message) :=
  map (pivot S guard (offset+2*pos) q row) answer

theorem bounded (size : ∀ j t c, Bounded (S j t c) 1)
    (offset pos : ℕ) (q : Coord U) (row : Message) :
    Bounded (bit S guard offset pos q row) 2 := by
  unfold bit pivot
  apply bounded_map
  change Bounded _ (1+1)
  apply bounded_bind
  · exact size _ _ _
  rintro (_ | ⟨_,s⟩)
  · exact bounded_constant _ _
  · exact size _ _ _

variable {C : Circuit} {R : Relation C.memory (2^p)} (f : C.Control → U)
    (zero : R 0 0)
    (wf : ∀ j t c, Live R R (fun z => (z.1,f z.2)) (S j t (f c)) 1 (Program.send (C.send j t c)))

def coord (q : Coordinate C) : Coord U := (q.1,f q.2)

def label {X : Type} (x : X × Coordinate C) : X × Coord U := (x.1,coord f x.2)

include zero wf

theorem exchange_live (j : ℕ) (q : Coordinate C) (word : Message) (shape : Message → Bool) :
    Live R R (label f) (exchange S guard j (coord f q) word shape) 1
      (CHVWireOracle.exchange C guard j q word shape) := by
  apply (wf j q.1 q.2).change zero (relay guard q.1 word shape)
    (relay guard q.1 word shape) rfl rfl
  rintro ⟨m,c⟩
  simp only [relay,Option.bind_some]
  split <;> rfl

theorem pivot_live (j : ℕ) (q : Coordinate C) (row : Message) :
    Live R R (label f) (pivot S guard j (coord f q) row) 2
      (CHVWireOracle.pivot C guard j q row) := by
  unfold pivot CHVWireOracle.pivot
  change Live _ _ _ _ (1+1) _
  apply (exchange_live S guard f zero wf j q row List.isEmpty).bind
  · rfl
  · rfl
  rintro ⟨_,s⟩
  exact exchange_live S guard f zero wf (j+1) s [] single

theorem live (offset pos : ℕ) (q : Coordinate C) (row : Message) :
    Live R R (label f) (bit S guard offset pos (coord f q) row) 2
      (CHVWireOracle.bit C guard offset pos q row) := by
  apply (pivot_live S guard f zero wf (offset+2*pos) q row).change zero
    (OwfCommit.CHVWireOracle.bitReport C) answer rfl rfl
  rintro ⟨_ | ⟨b,_ | ⟨b',m⟩⟩,q⟩ <;> rfl

end
end OwfCommit.HonestSuffixBit
