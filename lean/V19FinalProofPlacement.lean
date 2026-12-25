import V19FinalProofKit
import V19AdaptiveProofTrial
import V19SlotProofPad
import V19SlotProofEstimate

/-! Place a raw record, a post-IH record and a complete witness side
by side in a single coherently produced trial tag. -/
namespace OwfCommit.V19FinalProof

open ClassicalInteraction V19MotionProof V19GaugeProof
open V19GaugeProof.Bank (Factors up label active slotRepair)
open V19SlotProofValid (start live size)
open V19SlotProofNested (Tag both)
open V19SlotProofLayout (Recorded wires)
open V19SlotProofCompare (cost)
open V19SlotProofFinish (CoarseBits AcceptBit block coarseExact)
open V19SlotProofReport (state)
open V19SlotProofFinalController (Pair Terminal program)
open V19RecordProofKit (Kit)
open V19GaugeProof.Emit (cellCode cellDecode cell_inverse Decoder)
open SourceStopExecution.Recorder (Record)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false


open V19AdaptiveProofTrialData (Device Tagged)
open V19CoherentProofPad (zeros)

variable {p j g q n k i b : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

abbrev fieldsWidth (q n : ℕ) := q+q+(n+1)

def pack (x y : Bits q) (z : Bits (n+1)) : Bits (fieldsWidth q n) :=
  Fin.append (Fin.append x y) z

def leftWire (q n : ℕ) : Fin q ↪ Fin (fieldsWidth q n) where
  toFun i := Fin.castAdd (n+1) (Fin.castAdd q i)
  inj' := fun _ _ e => Fin.ext (congrArg (fun l : Fin (fieldsWidth q n) => l.val) e)

def middleWire (q n : ℕ) : Fin q ↪ Fin (fieldsWidth q n) where
  toFun i := Fin.castAdd (n+1) (Fin.natAdd q i)
  inj' := fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))

def rightWire (q n : ℕ) : Fin (n+1) ↪ Fin (fieldsWidth q n) where
  toFun := Fin.natAdd (q+q)
  inj' := fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))

structure Placement (p j g q n k : ℕ) where
  D : Device p (fieldsWidth q n)
  E : Device p 1
  left : D.j ≤ j
  right : E.j ≤ g
  costJ : 128*D.word.length + (2*j+(j+1)^3) ≤ k
  costE : 128*E.word.length + (2*g+(g+1)^3) ≤ k
  freeJ : 2*(j+2) ≤ k
  freeE : 2*(g+2) ≤ k
  time : cost (q+1) ≤ k

variable (P : Placement p j g q n k)

def Placement.wire : Fin (fieldsWidth q n) ↪ Fin j :=
  P.D.read.trans (Fin.castLEEmb P.left)

def Placement.fields : Fields p j g q n k where
  kit :=
    { r := (leftWire q n).trans P.wire
      a := Fin.castLE P.right (P.E.read 0)
      W := V19SlotProofPad.word (p := p) rfl P.D.word P.left
      A := V19SlotProofPad.word (p := p) rfl P.E.word P.right
      timeJ := by rw [V19SlotProofPad.budget_eq]; exact P.costJ
      timeE := by rw [V19SlotProofPad.budget_eq]; exact P.costE
      freeJ := P.freeJ
      freeE := P.freeE
      time := P.time }
  checked := (middleWire q n).trans P.wire
  witness := (rightWire q n).trans P.wire

variable (code : Record i b ↪ Bits q)
    (raw checked : Option X → Record i b) (out : Option X → Option (Bits n))

def jointCode (x : X) : Bits (fieldsWidth q n) :=
  pack (code (raw (some x))) (code (checked (some x))) (cellCode n (out (some x)))

theorem Placement.carries (J : Instrument X (2^p)) (E : Instrument Y (2^p))
    (pred : Y → Bool)
    (h : Tagged P.D rfl J (jointCode code raw checked out))
    (e : Tagged P.E rfl E (fun x _ => pred x))
    (blank : code (raw none) = zeros q) (blank' : code (checked none) = zeros q)
    (empty : out none = none) :
    Carries P.fields code J E rfl raw checked out pred := by
  obtain ⟨t,recT,read⟩ := h
  obtain ⟨u,recU,flag⟩ := e
  have cell (x) (a : Fin (J.rank x)) (l : Fin (fieldsWidth q n)) :
      V19SlotProofPad.tag J t P.left ⟨x,a⟩ (P.wire l) = jointCode code raw checked out x l :=
    (V19SlotProofPad.atWire J t P.left ⟨x,a⟩ (P.D.read l)).trans (congrFun (read x a) l)
  refine ⟨V19SlotProofPad.tag J t P.left,V19SlotProofPad.tag E u P.right,
    V19SlotProofPad.recorded J rfl t P.D.word P.left recT,
    V19SlotProofPad.recorded E rfl u P.E.word P.right recU,?_,?_,?_,?_⟩
  · refine V19AdaptiveProofTrialData.coarse J _ raw code _ blank ?_
    intro x a
    funext l
    exact (cell x a (leftWire q n l)).trans (by simp [jointCode,pack,leftWire])
  · refine V19AdaptiveProofTrialData.coarse J _ checked code _ blank' ?_
    intro x a
    funext l
    exact (cell x a (middleWire q n l)).trans (by simp only [jointCode,pack,middleWire,Function.Embedding.coeFn_mk,Fin.append_left,Fin.append_right])
  · refine V19AdaptiveProofTrialData.coarse J _ out (cellCode n) _ ?_ ?_
    · rw [empty]; rfl
    intro x a
    funext l
    exact (cell x a (rightWire q n l)).trans (by simp [jointCode,pack,rightWire])
  · exact V19SlotProofEstimate.acceptBit J E _ pred _ fun x a =>
      (V19SlotProofPad.atWire E u P.right ⟨x,a⟩ (P.E.read 0)).trans (congrFun (flag x a) 0)

end
end OwfCommit.V19FinalProof
