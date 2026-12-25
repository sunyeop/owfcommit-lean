import V19LastProofPlan
import V19LastProofTape

/-! A bounded ticket is the public request, two random bits, and any
compact history through the last scheduled measured call. The same
encoding is used by the reversible marker and both observers. -/
namespace OwfCommit.V19LastProofTicket

open ClassicalInteraction
open V19StackProofCode (Word)
open V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofMul
open V19RoutineProofFlush (fits_of_computes)
open V19RoutineProofPair (pack pair pack_len)
open V19RoutineProofScan (project prefixLen wrap)
open V19RoutineProofPredicate (natLt iteWord)
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine)
open V19DecodeProofList (Commands)
open V19HonestProofBits (len)
open V19GateStream (rawStep)
open V19DecodeProofWalk (Steps)
open V19ScheduleProofPlan (Plan pad pad_read bytes bytes_length)
open V19CoherentProofShape (Setup physical bits of_bits zeroes)
open V19BootProofScript (History)
open V19BootProofTape (Tape)
open V19CircuitProofTable (room lift source extended)
open V19RoutineProofSlice (take drop)
open V19RoutineProofTable (Given table)
open V19RoutineProofLoop (Range)
open V19RoutineProofSum (numEq)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2300

open V19LastProofPlan (Short Job)
open GraphWire (frame)
open V19RoutineProofPair (mk)
open V19RoutineProofRelease (literal)

structure Ticket {X : Type} (e t : X → ℕ) where
  i : X
  x : Bits 2
  h : Short (e i) (t i)

variable {X : Type} {r p e t : X → ℕ} {u : X → Word}

def key (u : X → Word) (z : Ticket e t) :=
  frame (u z.i) ++ List.ofFn z.x ++ pack z.h.val.length (bytes z.h.val)

def scale (r : X → ℕ) (z : Ticket e t) := r z.i

structure Fields (r : X → ℕ) (u : X → Word) (p e t : X → ℕ) : Prop where
  input : Fits r u
  present : ∀ i, r i ≤ (u i).length
  security : Computes r u (digits r)
  width : Computes r u (digits p)
  slot : Computes r u (digits e)
  steps : Computes r u (digits t)

namespace Fields

variable (D : Fields r u p e t)

include D in
theorem large (z : Ticket e t) : scale r z ≤ (key u z).length := by
  have := D.present z.i
  simp only [scale,key,List.length_append,GraphWire.frame_length]
  omega

include D in
theorem fit : Fits (scale r (e := e) (t := t)) (key u) := by
  have n := size D.input D.steps
  have m := size D.input D.slot
  have h : Poly r (fun i => (u i).length) := D.input
  have K := ((h.add h).add (const _ 5)).add (n.add (n.mul m))
  apply (K.restrict Ticket.i).mono
  intro z
  have l := z.h.property
  have len := Nat.mul_le_mul_right (e z.i) l
  simp only [key,List.length_append,GraphWire.frame_length,List.length_ofFn,pack_len,bytes_length]
  omega

abbrev clock (r : X → ℕ) (e t : X → ℕ) := scale r (e := e) (t := t)

include D in
theorem split :
    Computes (clock r e t) (key u) (fun z => u z.i) ∧
    Computes (clock r e t) (key u) (fun z => List.ofFn z.x) ∧
    Tape (clock r e t) (key u) (fun z => z.h.val) := by
  have F := D.fit
  have R : Computes (clock r e t) (key u) (fun z =>
      frame (u z.i) ++ (List.ofFn z.x ++ pack z.h.val.length (bytes z.h.val))) :=
    (identity _ _).output fun _ => List.append_assoc ..
  obtain ⟨U,S⟩ := project F R
  have X₀ := (take F S (number F 2)).output (w := fun z => List.ofFn z.x)
    (fun _ => List.take_left' List.length_ofFn)
  have Y : Computes (clock r e t) (key u)
      (pair (fun z => z.h.val.length) (fun z => bytes z.h.val)) :=
    (drop F S (number F 2)).output fun _ => List.drop_left' List.length_ofFn
  have T := fits_of_computes Y F
  exact ⟨U,X₀,U.seq (D.slot.restrict Ticket.i),Y.seq (V19RoutineProofPair.head T),
    Y.seq (V19RoutineProofPair.tail T)⟩

end Fields

theorem assemble {Y : Type} {b : Y → ℕ} {v : Y → Word} (z : Y → Ticket e t)
    (h : Fits b v) (U : Computes b v (fun i => u (z i).i))
    (B : Computes b v (fun i => List.ofFn (z i).x))
    (H : Tape b v (fun i => (z i).h.val)) :
    Computes b v (fun i => key u (z i)) :=
  cat h (cat h (wrap h U) B) (mk h H.length H.bits)

def test (A : ∀ i, Job (p i) (e i) (t i)) (z : Ticket e t) :=
  (A z.i).test z.x z.h

end
end OwfCommit.V19LastProofTicket
