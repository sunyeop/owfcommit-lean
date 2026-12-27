import OwfCommit.Arguments.Initialization.Panel

/-! One finite machine schedules every member of the indexed family.
The first and second calls of the same stage return identical instructions,
even when the intervening unitary wrote a nonzero measurement slot. -/
namespace OwfCommit.ProverInitializationController

open StackProgramCode (Word)
open StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmPair (pack pair pack_len)
open WordAlgorithmScan (project prefixLen wrap)
open WordAlgorithmPredicate (natLt iteWord)
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine)
open VerifierInputLoad (gatesOf)
open RoundSchedulePlan (Plan bytes bytes_length)
open CoherentSimulationShape (Setup bank reads outputs input input_length clock clock_length zeroes)
open CoherentSimulationStage (Bounded ComputesPlan)
open CoherentSimulationAligned (request)
open CoherentSimulationReport (answer)
open CoherentSimulationMachine (emitRequest emitAnswer)
open VerifierInputList (Commands)
open HonestImplementationCases (Bit)
open ProverInitializationTape (Tape)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false

open ProverInitializationPanel (Shape Sized View setup B raw size tape valid fit fields history pull sizeBound)

variable {X : Type} (S : Shape X) {d : X → ℕ}
    (P : ∀ i, Bits (S.c i) → Plan (d i) (S.k i))

def response (v : View S) : Word :=
  if v.hist.length < (B v).t then
    List.ofFn (request (B v) (gatesOf ((P v.i v.x).word v.hist)))
  else List.ofFn (answer (B v) ((P v.i v.x).accept v.hist))

theorem ready (M : Machine) (ok : ∀ v : View S, Outputs M (size v) (raw v) (response S P v))
    (i : X) : ComputesPlan (setup S i) M (P i) := by
  constructor
  · intro x h lt
    let v : View S := ⟨i,x,h,[],by rw [List.append_nil]; exact lt.le⟩
    have eq := ok v
    rw [response,ite_eq_left (show v.hist.length < (B v).t from lt)] at eq
    simp only [raw,tape,v,List.append_nil] at eq
    exact eq
  · intro x h lt y
    let v : View S := ⟨i,x,h,[y],by rw [List.length_append,List.length_singleton]; exact lt⟩
    have eq := ok v
    rw [response,ite_eq_left (show v.hist.length < (B v).t from lt)] at eq
    exact eq
  · intro x h endTime
    let v : View S := ⟨i,x,h,[],by rw [List.append_nil]; exact endTime.le⟩
    have eq := ok v
    rw [response,ite_eq_right (show ¬ v.hist.length < (B v).t from Nat.not_lt.mpr endTime.ge)] at eq
    simp only [raw,tape,v,List.append_nil,endTime] at eq
    exact eq

def Callable : Prop :=
  ∀ {Y : Type} (p : Y → X) {r : Y → ℕ} {u : Y → Word} (x : ∀ i, Bits (S.c (p i)))
    (h : ∀ i, List (Bits (S.k (p i)))),
    Fits r u → Poly r (fun i => S.n (p i)) → Computes r u (fun i => S.u (p i)) →
    Computes r u (fun i => List.ofFn (x i)) → Tape r u h → (∀ i, (h i).length ≤ S.t (p i)) →
    Commands r u (fun i => gatesOf ((P (p i) (x i)).word (h i))) ∧
      Bit r u (fun i => (P (p i) (x i)).accept (h i))

theorem compute (ok : Sized S) (call : Callable S P) :
    Computes (size (S := S)) raw (response S P) := by
  have F := fit S
  have L := pull (S := S) ok.width
  have K := pull (S := S) ok.slot
  have T := pull (S := S) ok.steps
  obtain ⟨V,H⟩ := history ok
  obtain ⟨D,E⟩ := call View.i View.x View.hist F (sizeBound S) (fields S).1 V H valid
  exact iteWord F (natLt F H.length T) (emitRequest B F L K D) (emitAnswer B F L K E)

theorem controller (ok : Sized S) (call : Callable S P) :
    ∃ M : Machine, ∀ i, ComputesPlan (setup S i) M (P i) := by
  obtain ⟨M,works⟩ := GateArithmeticEmit.release (fit S) (compute S P ok call)
  exact ⟨M,ready S P M works⟩

end
end OwfCommit.ProverInitializationController
