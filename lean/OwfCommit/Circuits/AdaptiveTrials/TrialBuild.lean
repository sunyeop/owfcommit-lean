import OwfCommit.Circuits.AdaptiveTrials.TrialRecord
import OwfCommit.Circuits.MeasuredPrograms.Endpoint

/-! Uniformly move the two auxiliary wires of the schedule to the end.
The readable output occupies a consecutive interval of the new suffix. -/
namespace OwfCommit.AdaptiveTrialBuild

open StackProgramCode (Word)
open StackProgramUnary (ones)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmSub
open WordAlgorithmTable (Given)
open WordAlgorithmSum (testLt numEq)
open GateArithmeticTable (room lift index)
open VerifierInputList (Commands)
open UniformWordMachine (Machine)
open GateStream (rawStep)
open CircuitWiringLayoutSizes (Sizes)
open MeasuredProgramInput (Config setup headerCode)
open MeasuredProgramEndpoint (device)
open PhysicalWorkspace (Program)
open RootCircuitPort (move)
open RootCircuitReorder (word width)
open AdaptiveTrialData (Device Built)
open AdaptiveTrialLayout (base)
open HonestImplementationBits (len)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false

variable {Y : Type} {r p c k t q : Y → ℕ} {u : Y → Word}

theorem reorder (W : ∀ i, Program (2^(p i+c i))) (input : Fits r u)
    (L : Computes r u (digits p)) (C : Computes r u (digits c))
    (B : Computes r u (digits fun i => (W i).bits))
    (F : Commands r u (fun i => (W i).forward.map rawStep)) :
    Computes r u (digits fun i => c i+((W i).bits+2)) ∧
    Commands r u (fun i => (word (c i) (W i)).map rawStep) := by
  have J := plus input C (plus input B (number input 2))
  have total := plus input L J
  have N : Computes r u (digits fun i => (W i).q) :=
    numEq total (fun i => by
      change p i + (c i + ((W i).bits+2)) = Nat.clog 2 (2^(p i+c i)) + (W i).bits + 2
      rw [width (p := p i) (c i)]
      omega)
  refine ⟨J,CircuitWiringCommands.commands
    (fun i => move (p i) (c i) (W i).bits (width (p := p i) (c i)))
    (fun i => (W i).forward) input N total ?_ F⟩
  have A := room input N
  have I := index input N
  have T := number A 2
  have Z := lift input N (plus input (plus input L C) B)
  exact testLt A I T (plus A Z I) (minus A I T)

abbrev config (r : Y → ℕ) (u : Y → Word) (p k t : Y → ℕ) : Config Y :=
  ⟨r,u,p,k,t,fun _ => 0⟩

theorem sizes (input : Fits r u) (R : Computes r u (digits r))
    (L : Computes r u (digits p)) (K : Computes r u (digits k))
    (T : Computes r u (digits t)) :
    Sizes r u (setup (config r u p k t)) :=
  ⟨input,L,K,T,number input 0,len input (headerCode (config r u p k t) input R)⟩

theorem generate (A : Config Y) (M : Machine) (S : Sizes A.size A.arg (setup A))
    (R : Computes A.size A.arg (digits A.size)) :
    Computes A.size A.arg (digits fun i => (device A M i).bits) ∧
    Commands A.size A.arg (fun i => (device A M i).forward.map rawStep) := by
  refine ⟨S.workspaceDigits M,?_⟩
  simp only [device,MeasuredProgramLayout.commands]
  exact SimulationBranchLayoutCode.commands (setup A) M S.input S.p S.k S.t S.c
    (headerCode A S.input R)

theorem assemble (W : ∀ i, Program (2^(p i+c i))) (line : ∀ i, Fin (q i) ↪ Fin (W i).bits)
    (b : Y → ℕ) (span : ∀ i l, (line i l).val = b i+l.val)
    (space : ∀ i, b i+q i ≤ (W i).bits) (input : Fits r u)
    (L : Computes r u (digits p)) (C : Computes r u (digits c))
    (Q : Computes r u (digits q)) (B : Computes r u (digits fun i => (W i).bits))
    (F : Commands r u (fun i => (W i).forward.map rawStep))
    (H : Computes r u (digits b)) :
    Built r u (fun i => AdaptiveTrialRecord.device (c i) (W i) (line i) (b i) (span i) (space i)) := by
  obtain ⟨J,U⟩ := reorder W input L C B F
  refine ⟨plus input C H,J,U,?_⟩
  have A := room input Q
  apply (plus A (lift input Q (plus input C H)) (index input Q)).output
  intro i
  apply congrArg ones
  exact ((AdaptiveTrialRecord.device (c i.1) (W i.1) (line i.1) (b i.1)
    (span i.1) (space i.1)).span i.2).symm

theorem offset (A : Config Y) (M : Machine) (S : Sizes A.size A.arg (setup A)) :
    Computes A.size A.arg (digits fun i => base (setup A i) M) :=
  plus S.input (number S.input 2) (plus S.input S.readDigits (S.workDigits M))

end
end OwfCommit.AdaptiveTrialBuild
