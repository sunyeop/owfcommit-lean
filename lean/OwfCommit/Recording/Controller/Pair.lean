import OwfCommit.Recording.Controller.Kit
import OwfCommit.Circuits.AdaptiveTrials.Trial
import OwfCommit.Recording.TrialWires.Pad
import OwfCommit.Recording.TrialWires.Estimate

/-! Pad the two independently generated words to common public widths.
Coarse labels and verdicts remain at their original wire addresses. -/
namespace OwfCommit.RecorderControllerKit

open ClassicalInteraction RepairOperation TrialSubspace
open TrialWireCompare (cost)
open TrialWireLayout (Recorded wires)
open TrialWireGate (budget)
open TrialWireNested (Tag)
open TrialWireFinish (AcceptBit CoarseBits)
open RootRepairGate (localRead)
open AdaptiveTrial (Device Tagged)
open CoherentSimulationPad (zeros)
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
  W := TrialWirePad.word (p := p) rfl D.word left
  A := TrialWirePad.word (p := p) rfl E.word right
  timeJ := by rw [TrialWirePad.budget_eq]; exact J
  timeE := by rw [TrialWirePad.budget_eq]; exact G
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
  refine ⟨TrialWirePad.tag A t left,TrialWirePad.tag B u right,
    TrialWirePad.recorded A rfl t D.word left recT,
    TrialWirePad.recorded B rfl u E.word right recU,?_,?_⟩
  · refine AdaptiveTrial.coarse A _ f code _ blank ?_
    intro x a
    funext i
    exact (TrialWirePad.atWire A t left ⟨x,a⟩ (D.read i)).trans (congrFun (read x a) i)
  · exact TrialWireEstimate.acceptBit A B _ test _ fun x a =>
      (TrialWirePad.atWire B u right ⟨x,a⟩ (E.read 0)).trans (congrFun (flag x a) 0)

end
end OwfCommit.RecorderControllerKit
