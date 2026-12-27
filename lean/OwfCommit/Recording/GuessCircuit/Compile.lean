import OwfCommit.Recording.GuessCircuit.Dilation
import OwfCommit.Circuits.MeasuredPrograms.Endpoint

/-! Generate one uniform gate word whose match decision compresses to an adaptive Boolean computation. -/
namespace OwfCommit.GuessCircuitCompile

open Matrix
open StackProgramCode (Word)
open StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmPredicate (natLt iteWord)
open UniformWordMachine (Machine)
open VerifierInputLoad (gatesOf)
open RoundSchedulePlan (bytes)
open CoherentSimulationStage (Bounded ComputesPlan)
open MeasuredProgramInput
open CoherentSimulationAligned (request)
open CoherentSimulationReport (answer)
open CoherentSimulationMachine (emitRequest emitAnswer)
open MeasuredProgramPlan (Plan)
open GuessCircuitPaths (effect scheduled)
open GuessCircuitDilation (physical)
open VerifierInputList (Commands)
open MeasuredProgramEndpoint (device)
open GateStream (rawStep)
open SimulationBranchLayout (realization)
open PhysicalReadout (Dilation)
open HonestImplementationBits (len)
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 2200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

abbrev Family {X : Type} (p k c : X → ℕ) := ∀ x, Bits (c x) → Plan Bool (2^p x) (k x)

variable {X : Type} {r p k t c : X → ℕ} {u : X → Word} {A : Config X}

structure Uniform (r : X → ℕ) (u : X → Word) (t : X → ℕ) (P : Family p k c) : Prop where
  input : Fits r u
  scale : Computes r u (digits r)
  memory : Computes r u (digits p)
  width : Computes r u (digits k)
  count : Computes r u (digits t)
  random : Computes r u (digits c)
  bounds : ∀ x b, MeasuredProgramPlan.Bounded (P x b) (t x)
  generate : ∀ {Y : Type} {s : Y → ℕ} {z : Y → Word} (a : Y → X) (coin : ∀ i, Bits (c (a i)))
    (h : ∀ i, List (Bits (k (a i)))), Fits s z → Computes s z (digits fun i => r (a i)) →
    Computes s z (fun i => u (a i)) → Computes s z (fun i => List.ofFn (coin i)) →
    Computes s z (fun i => bytes (h i)) → Computes s z (digits fun i => (h i).length) →
    (∀ i, (h i).length ≤ t (a i)) →
    Commands s z (fun i => gatesOf ((P (a i) (coin i)).word (h i))) ∧
    Computes s z (fun i => [(P (a i) (coin i)).output (h i)])

variable (P : Family A.p A.k A.c)

def response (z : View A) : Word :=
  if z.hist.length < (B z).t then
    List.ofFn (request (B z) (gatesOf ((P z.J z.x).word z.hist)))
  else List.ofFn (answer (B z) ((P z.J z.x).output z.hist))

theorem ready (M : Machine) (ok : ∀ z : View A, Outputs M
    (MeasuredProgramInput.r z) (MeasuredProgramInput.u z) (response P z))
    (a : X) : ComputesPlan (setup A a) M (scheduled (P a)) := by
  constructor
  · intro x h lt
    let z : View A := ⟨a,x,h,[],by rw [List.append_nil]; exact lt.le⟩
    have eq := ok z
    rw [response,ite_eq_left (show z.hist.length < (B z).t from lt)] at eq
    simp only [MeasuredProgramInput.u,tape,z,List.append_nil] at eq
    exact eq
  · intro x h lt y
    let z : View A := ⟨a,x,h,[y],by rw [List.length_append,List.length_singleton]; exact lt⟩
    have eq := ok z
    rw [response,ite_eq_left (show z.hist.length < (B z).t from lt)] at eq
    exact eq
  · intro x h done
    let z : View A := ⟨a,x,h,[],by rw [List.append_nil]; exact done.le⟩
    have eq := ok z
    rw [response,ite_eq_right (show ¬ z.hist.length < (B z).t from Nat.not_lt.mpr done.ge)] at eq
    simp only [MeasuredProgramInput.u,tape,z,List.append_nil,done] at eq
    exact eq

variable (S : Uniform A.size A.arg A.t P)

include S in
theorem compute :
    Computes (@MeasuredProgramInput.r _ A) MeasuredProgramInput.u (response (A := A) P) := by
  have inp := fits A
  have bound := scale A
  have R := (field A).1
  let j := fun z : View A => z.J
  have L := R.compose (f := j) S.memory bound
  have K := R.compose (f := j) S.width bound
  have T := R.compose (f := j) S.count bound
  have N := R.compose (f := j) S.random bound
  obtain ⟨V,D,E⟩ := contents (A := A) T N K
  obtain ⟨cmd,out⟩ := S.generate j View.x View.hist inp (R.compose (f := j) S.scale bound)
    R V D E valid
  exact iteWord inp (natLt inp E T) (emitRequest B inp L K cmd)
    (emitAnswer B inp L K (a := fun z => (P z.J z.x).output z.hist) out)

structure Device (d : ℕ) where
  word : PhysicalWorkspace.Program d
  valid : word.Preserves

abbrev Device.dilation {d : ℕ} (D : Device d) := physical (D.word.circuit D.valid)

def Emits (r : X → ℕ) (u : X → Word) (D : ∀ x, Device (2^p x)) : Prop :=
  Computes r u (digits fun x => (D x).word.q) ∧
    Commands r u (fun x => (D x).word.forward.map rawStep)

theorem build {Q : Family p k c} (H : Uniform r u t Q) :
    ∃ D : ∀ x, Device (2^p x), Emits r u D ∧
      ∀ x, (D x).dilation.initᴴ * (D x).dilation.accept * (D x).dilation.init = effect (Q x) (t x) := by
  let A : Config X := ⟨r,u,p,k,t,c⟩
  obtain ⟨M,ok⟩ := GateArithmeticEmit.release (fits A) (compute (A := A) Q H)
  let valid := fun x => SimulationBranchLayout.valid (setup A x) M (MeasuredProgramEndpoint.width A x) rfl
  refine ⟨fun x => ⟨device A M x,valid x⟩,⟨?_,?_⟩,?_⟩
  · have sizes : CircuitWiringLayoutSizes.Sizes r u (setup A) :=
      ⟨H.input,H.memory,H.width,H.count,H.random,len H.input (headerCode A H.input H.scale)⟩
    apply (sizes.physicalDigits M).output
    intro x
    simp only [digits,device,MeasuredProgramLayout.space]
  · simp only [device,MeasuredProgramLayout.commands]
    exact SimulationBranchLayoutCode.commands (setup A) M H.input H.memory H.width H.count H.random
      (headerCode A H.input H.scale)
  · intro x
    have bound : Bounded (setup A x) (scheduled (Q x)) := ⟨fun b => H.bounds x b⟩
    exact GuessCircuitDilation.compress (device A M x) (valid x) (Q x)
      (realization (setup A x) M (MeasuredProgramEndpoint.width A x) rfl (scheduled (Q x))
        bound (ready (A := A) Q M ok x))

end
end OwfCommit.GuessCircuitCompile
