import OwfCommit.Recording.Construction.Branch
import OwfCommit.Recording.ResponseSampler.Loop
import OwfCommit.Extraction.HonestSuffix.Code
import OwfCommit.Simulation.Coherent.Shape

/-! A branch register stores the packed public prefix, the retained
target, and the current transcript and sender control. The target
drops one bit per round even when the recording flag changes it. -/
namespace OwfCommit.BranchCircuitState

open ClassicalInteraction
open StackProgramCode (Word)
open MeasuredProgramPlan (Plan)
open ResponseSamplerLocal (constant bind)
open ResponseSamplerLoop (loop atTick update inside done)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open HonestSuffixCode (Point point cell)
open ResponseSamplerOption (encode)
open RecorderConstructionNode (Row History tick next extend)
open RecorderConstructionBranch (Body)
open CoherentSimulationShape (bits of_bits zeroes)
open GraphWire (frame)
open HonestSuffixTape (pack)

abbrev Record := Word × Word × Point
abbrev State := Option Record

def record (c : Record) : Word := frame c.1 ++ (frame c.2.1 ++ point c.2.2)

def initial {n : ℕ} (prior : Word) (y : Bits n) (q : Point) : State :=
  some (prior,List.ofFn y,q)

def target (n : ℕ) (v : Word) := bits n ((v ++ zeroes n).take n)

theorem target_list (n : ℕ) (v : Word) :
    List.ofFn (target n v) = (v ++ zeroes n).take n := by
  apply of_bits
  rw [List.length_take,List.length_append,CoherentSimulationShape.zeroes_len]
  omega

theorem target_exact {n : ℕ} (y : Bits n) : target n (List.ofFn y) = y := by
  apply List.ofFn_injective
  rw [target_list,List.take_left' List.length_ofFn]

def save {c : ℕ} (prior : Word) : Option (Row Point c) → State :=
  Option.map (fun z => (prior ++ (List.ofFn z.1 ++ [z.2.1]),
    List.ofFn (Fin.tail z.2.2.2),z.2.2.1))

def finish (o : State) : Word := encode cell (o.map fun z => (z.1,z.2.2))

def result {m w : ℕ} (prior : Word) (o : Option (History Point m w)) : Word :=
  encode cell (o.map fun z => (prior ++ pack z.1,z.2))

theorem prepend {m w : ℕ} (o : Option (History Point m w)) (prior : Word)
    (x : Bits (w+m)) (b : Bool) :
    result prior (o.map (extend x b)) = result (prior ++ (List.ofFn x ++ [b])) o := by
  cases o with
  | none => rfl
  | some z =>
    simp only [result,Option.map_some,extend,pack,List.append_assoc,List.singleton_append]

theorem result_empty {m w : ℕ} (o : Option (History Point m w)) :
    result [] o = encode HonestSuffixCode.payload o := by
  cases o <;> rfl

variable {D k : ℕ} (B : Body Point D k) (t : ℕ)

def act (pos c : ℕ) (flag : Bool) : State → Plan State D k
  | none => constant none
  | some (prior,y,q) => ResponseSamplerLocal.map (B pos c q flag (target (c+1) y)) (save prior)

def step (m w pos selector i : ℕ) : State → Plan State D k :=
  act B (pos+i) (w+(m-(i+1))) (decide (selector-i=1))

abbrev schedule (m w pos selector : ℕ) (o : State) := loop o t (step B m w pos selector) m

theorem shift (m w pos : ℕ) (s : Fin (m+2)) :
    (fun i => step B (m+1) w pos s.val (i+1)) = step B m w (pos+1) (next s).val := by
  funext i
  unfold step next
  simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_sub]
  rw [show pos+(i+1) = pos+1+i by omega,show i+1 = 1+i by omega]

theorem first (m w pos : ℕ) (s : Fin (m+2)) (prior : Word)
    (y : Bits (w+(m+1))) (q : Point) :
    step B (m+1) w pos s.val 0 (initial prior y q) =
      ResponseSamplerLocal.map (B pos (w+m) q (tick s) y) (save prior) := by
  simp only [step,initial,Nat.add_zero,Nat.sub_zero,
    act,target_exact,tick]
  rfl

end
end OwfCommit.BranchCircuitState
