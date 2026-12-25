import V19RecordProofKit
import V19AdaptiveProofTrial
import V19SlotProofPad
import V19SlotProofEstimate

/-! Pad the two independently generated words to common public widths.
Coarse labels and verdicts remain at their original wire addresses. -/
namespace OwfCommit.V19RecordProofKit

open ClassicalInteraction V19MotionProof V19GaugeProof
open V19SlotProofCompare (cost)
open V19SlotProofLayout (Recorded wires)
open V19SlotProofGate (budget)
open V19SlotProofNested (Tag)
open V19SlotProofFinish (AcceptBit CoarseBits)
open V19RootRepairGate (localRead)
open V19AdaptiveProofTrial (Device Tagged)
open V19CoherentProofPad (zeros)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {p j g n k : ℕ} (D : Device p n) (E : Device p 1)
  (left : D.j ≤ j) (right : E.j ≤ g)
  (J : 128*D.word.length + (2*j+(j+1)^3) ≤ k)
  (G : 128*E.word.length + (2*g+(g+1)^3) ≤ k)
  (freeJ : 2*(j+2) ≤ k) (freeE : 2*(g+2) ≤ k) (time : cost (n+1) ≤ k)

def pair (left : D.j ≤ j) (right : E.j ≤ g)
    (J : 128*D.word.length + (2*j+(j+1)^3) ≤ k)
    (G : 128*E.word.length + (2*g+(g+1)^3) ≤ k)
    (freeJ : 2*(j+2) ≤ k) (freeE : 2*(g+2) ≤ k) (time : cost (n+1) ≤ k) :
    Kit p j g n k where
  r := D.read.trans (Fin.castLEEmb left)
  a := Fin.castLE right (E.read 0)
  W := V19SlotProofPad.word (p := p) rfl D.word left
  A := V19SlotProofPad.word (p := p) rfl E.word right
  timeJ := by rw [V19SlotProofPad.budget_eq]; exact J
  timeE := by rw [V19SlotProofPad.budget_eq]; exact G
  freeJ := freeJ
  freeE := freeE
  time := time

variable {X Y Z : Type} [Fintype X] [Fintype Y]
  (A : Instrument X (2^p)) (B : Instrument Y (2^p))
  (f : Option X → Z) (test : Y → Bool) (code : Z ↪ Bits n)

theorem paired (h : Tagged D rfl A (fun x => code (f (some x))))
    (e : Tagged E rfl B (fun x _ => test x))
    (blank : code (f none) = zeros n) :
    Certified (pair D E left right J G freeJ freeE time) code A B rfl
      (Bank.label A f) test := by
  obtain ⟨t,recT,read⟩ := h
  obtain ⟨u,recU,flag⟩ := e
  refine ⟨V19SlotProofPad.tag A t left,V19SlotProofPad.tag B u right,
    V19SlotProofPad.recorded A rfl t D.word left recT,
    V19SlotProofPad.recorded B rfl u E.word right recU,?_,?_⟩
  · refine V19AdaptiveProofTrial.coarse A _ f code _ blank ?_
    intro x a
    funext i
    exact (V19SlotProofPad.atWire A t left ⟨x,a⟩ (D.read i)).trans (congrFun (read x a) i)
  · exact V19SlotProofEstimate.acceptBit A B _ test _ fun x a =>
      (V19SlotProofPad.atWire B u right ⟨x,a⟩ (E.read 0)).trans (congrFun (flag x a) 0)

end
end OwfCommit.V19RecordProofKit
