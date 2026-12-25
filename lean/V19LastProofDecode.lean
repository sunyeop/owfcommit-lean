import V19LastProofSteps
import V19LastProofTape

/-! The physical record can be read directly from the computational basis.
Both terminal observers read the same completed suffix, independently of
the phase or value of the private register. -/
namespace OwfCommit.V19LastProofDecode

open ClassicalInteraction Matrix SimulatorCost V19FiniteGateSet
open V19DecodeProofWalk (Steps)
open V19BootProofScript (History)
open V19LastProofLocal (Test)
open V19LastProofArm (Coord desc desc_inj desc_length)
open V19LastProofPack (blank blank_position)
open V19LastProofView (View)
open V19ScheduleProofPlan (Plan pad pad_read bytes)
open V19CoherentProofShape (Setup physical)
open V19CoherentProofLayout (stage)
open V19CoherentProofStage (ComputesPlan Bounded state)
open V19BridgeProofPad (matrix position widen Correct)
open V19BridgeProofPrepare (direct)
open V19UniformWordMachine (Machine)
open V19MeasuredGateError (kraus)
open ProverResponseLaw (insert)
open V19PathProofTree (traces length_outcome outcome_injective)
open V19CHVBranchTransport (embed)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2400

open V19LastProofPlan
open V19LastProofRotate (placed tick tick_eq)
open V19LastProofSteps (prior second third)
open V19CoherentProofPad (slice)
open private OwfCommit.V19NPLocalResponse.insert_comp from V19NPLocalResponse

variable {p e t k a : ℕ} (A : Job p e t) (C : Covers A a k)
    (header : List Bool) (M : Machine)
    (ok : ComputesPlan (setup p a k t header) M (plan A C))

local notation "B" => setup p a k t header
local notation "β" => fun _ : Fin k => false
local notation "T" => traces A.calls
local notation "G" => second (p := p) (a := a) (k := k) (t := t) header M
local notation "H" => third (p := p) (a := a) (k := k) (t := t) header M
local notation "I" => prior (p := p) (a := a) (k := k) (t := t) header M

open V19LastProofTape (part part_append unpack)
open V19CoherentProofShape (traceWord clock clock_length input)
open V19LastProofPack (index desc_index)
open V19LastProofRotate (row desc_placed)
open V19CoherentProofPad (zeros)

def offset (p a t : ℕ) (header : List Bool) := p+a+1+header.length+(t+2+1)

def coin (p a t : ℕ) (header v : List Bool) :=
  part 2 (v.drop (offset p a t header))

def results (p a e k t : ℕ) (header v : List Bool) : Short e t :=
  ⟨V19LastProofTape.read e k t (v.drop (offset p a t header + 2)),by simp⟩

def privateBits (p a : ℕ) (v : List Bool) := index (p+a) (v.take (p+a))

theorem local_data (x : Bits 2) (h : History k) (l : h.length ≤ t+2) (j : Coord (p+a)) :
    ∃ tail : List Bool, let v := desc (placed B M x h j); privateBits p a v = j ∧ v.drop (offset p a t header) = List.ofFn x ++ (bytes h ++ tail) := by
  let suffix := V19CoherentProofShape.zeroes (((t+2) - h.length)*k) ++
    V19CoherentProofShape.zeroes (V19CoherentProofShape.work B M) ++
    List.ofFn (zeros (V19CoherentProofShape.outputs B)) ++ [false,false] ++ [false,false]
  let leading := desc j ++ [false] ++ header ++ clock B h.length
  have L : leading.length = offset p a t header := by
    simp only [leading,List.length_append,desc_length,List.length_singleton,clock_length B l]
    rfl
  have view : desc (placed B M x h j) = leading ++ (List.ofFn x ++ (bytes h ++ suffix)) := by
    rw [desc_placed _ _ _ _ l]
    simp only [V19LastProofRotate.row,traceWord,input,leading,suffix,List.append_assoc,List.cons_append,List.nil_append]
  refine ⟨suffix,?_⟩
  dsimp only
  constructor
  · rw [privateBits,desc_placed _ _ _ _ l,List.take_left' (desc_length j),V19LastProofPack.index_desc]
  · rw [view,List.drop_left' L]

theorem decode (x : Bits 2) (h : History e) (l : h.length = t) (tail : History k)
    (len : tail.length ≤ 2) (j : Coord (p+a)) :
    let v := desc (placed B M x (expand k h ++ tail) j)
    privateBits p a v = j ∧ coin p a t header v = x ∧
      results p a e k t header v = short e t (expand k h) := by
  have le : (expand k h ++ tail).length ≤ t+2 := by
    rw [List.length_append,length_expand,l]
    omega
  obtain ⟨w,K,L⟩ := local_data (p := p) (a := a) (t := t) header M x _ le j
  refine ⟨K,?_,?_⟩
  · rw [coin,L,part_append]
  · apply Subtype.ext
    change V19LastProofTape.read e k t ((desc (placed B M x (expand k h ++ tail) j)).drop
      (offset p a t header + 2)) = compress e ((expand k h).take t)
    rw [← List.drop_drop,L,List.drop_left' List.length_ofFn,bytes,List.flatMap_append,List.append_assoc]
    rw [show (expand k h).take t = expand k h from List.take_of_length_le
      ((length_expand k h).trans l).le]
    exact unpack e t (expand k h) ((length_expand k h).trans l) _

end
end OwfCommit.V19LastProofDecode
