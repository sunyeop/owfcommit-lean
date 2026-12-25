import V19JobProof
import V19HonestProofLayout
import V19GaugeProofBase

/-! The parent jobs have different widths. The public row schedule fixes
all positions and widths before the sender takes its first step. -/
namespace OwfCommit.V19ParentProof

open ClassicalInteraction
open V19UniformSender (Program memory width)
open V19HonestProofPlan (SpecRow plan)
open V19HonestProofLayout (code)
open V19ResponderProofLocal (bind constant map bounded_bind bounded_map)
open V19ResponderProofLoop (loop)
open V19RoutineProofSequence (serial total)
open V19FlowProofPlan (Plan Bounded)
open V19JobProof (act exchange exchange_bounded)
open V19TailProofCode (Point)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

abbrev Cursor := V19JobProof.State
abbrev Schedule := List SpecRow
abbrev Report := Transcript × Message × Message

def slot (l : Schedule) (i : ℕ) := l[i]?.getD (0,0)

def Ready (l : Schedule) (k : ℕ) := ∀ a ∈ l, a.1 + a.2 ≤ k

theorem ready (l : Schedule) (k : ℕ) (le : (serial code l).length ≤ k) : Ready l k := by
  rw [V19RoutineProofSequence.serial_size] at le
  induction l with
  | nil => simp [Ready]
  | cons a l ih =>
    rw [V19RoutineProofSequence.total_cons] at le
    intro b h
    rcases List.mem_cons.mp h with rfl | h
    · simp only [V19RoutineProofSequence.cost,code,V19RoutineProofPair.pack_len,
        V19StackProofUnary.ones,List.length_replicate] at le
      omega
    · exact ih (by omega) b h

theorem slot_get {l : Schedule} {i : ℕ} (hi : i < l.length) :
    slot l i = l.get ⟨i,hi⟩ := by
  simp only [slot,List.getElem?_eq_getElem hi,Option.getD_some,List.get_eq_getElem]

theorem room_slot {l : Schedule} {k i : ℕ} (H : Ready l k) (hi : i < l.length) :
    (slot l i).1 + (slot l i).2 ≤ k := by
  rw [slot_get hi]
  exact H _ (List.get_mem ..)

variable (A : Program) (n k : ℕ) (rule : PublicStop.Rule)

def row (j : ℕ) (l : Schedule) (i : ℕ) :=
  act A n k rule (j+2*i) (slot l i).1 (slot l i).2

def walk (j : ℕ) (l : Schedule) (q : Cursor) :=
  loop q 3 (row A n k rule j l) l.length

def attach (t : Transcript) : Option (Message × Message) → Option Report :=
  Option.map fun z => (t,z.1,z.2)

def mask (j : ℕ) : Cursor → Plan (Option Report) (memory A n) k
  | none => constant none
  | some (t,c) => map (V19SendProofPlan.send A n k j t c) (attach t)

def execute (j z : ℕ) (l : Schedule) (q : Cursor) :=
  bind (walk A n k rule j l q) (l.length*3) (mask A n k z)

variable (bound : A.gates.fuel n ≤ k)
include bound

theorem walk_bounded (j : ℕ) (l : Schedule) (q : Cursor) (room : Ready l k) :
    Bounded (walk A n k rule j l q) (l.length*3) := by
  apply V19ResponderProofLoop.bounded
  intro i hi s
  have h : (slot l i).2 ≤ k := (Nat.le_add_left _ _).trans (room_slot room hi)
  exact bounded_bind _ _ _ (V19TailProofCoins.bounded (width A n) k _ h) fun x =>
    bounded_bind _ _ _ (exchange_bounded A n k rule bound (j+2*i)
      (InteractiveHashing.encodeRow (slot l i).1 x) s) (exchange_bounded A n k rule bound (j+2*i+1) [])

theorem mask_bounded (j : ℕ) (q : Cursor) : Bounded (mask A n k j q) 1 := by
  rcases q with _ | ⟨t,c⟩
  · exact V19ResponderProofLocal.bounded_constant _ _
  · exact bounded_map _ _ _ (V19SendProofPlan.send_bounded A n k bound j t c)

theorem execute_bounded (j z : ℕ) (l : Schedule) (q : Cursor) (room : Ready l k) :
    Bounded (execute A n k rule j z l q) (l.length*3+1) :=
  bounded_bind _ _ _ (walk_bounded A n k rule bound j l q room) (mask_bounded A n k bound z)

end
end OwfCommit.V19ParentProof
