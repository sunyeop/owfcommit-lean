import OwfCommit.Circuits.PrivateRegisters.Select
import OwfCommit.Circuits.PrivateRegisters.Source
import OwfCommit.Circuits.Transcript.Basic

/-!
# Choosing a simulator from the public dimension of the private register

For a power-of-two dimension use the recorder on the given private register.
Otherwise the verifier's guard forces idle behavior. Run the silent recorder
in dimension one, leaving the input register and its reference untouched.
Both branches use the same chronological decoder.
-/
namespace OwfCommit.PrivateDimension

open ArgumentReduction RelationExecution ClassicalInteraction OutputChannel
open TranscriptCircuit (Subject Simulator Recorder readoutFailure)
open TranscriptBuffer (Processor)
open TranscriptBridge (Event)
open SourceSimulator (inputSize)
open private OwfCommit.SourceSimulator.sum_bound from OwfCommit.Simulation.SourceSimulator

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000
set_option maxRecDepth 3300

/-- There is no input for a witness, reference or initial state here. -/
structure Plan (d : ℕ) where
  size : ℕ
  read : Fin size → List Event
  channel : Channel d (d*size)

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)
  {H : Processor} (S : Simulator H) (A : Subject)

def direct (n : ℕ) (x : Message) (d : ℕ) (hd : 2^Nat.clog 2 d = d) : Plan d :=
  ⟨_, Simulator.read D S A n x d,Simulator.channel D S A n x d hd⟩

theorem one : 2^Nat.clog 2 1 = 1 := by simp

def silent (n : ℕ) (x : Message) (d : ℕ) : Plan d :=
  ⟨_,Simulator.read D S inactiveVerifier n x 1,bypass d (Simulator.channel D S inactiveVerifier n x 1 one)⟩

/--
The statement, public parameter and private dimension determine the
simulation plan before the joint input state is known.
-/
def plan (n : ℕ) (x : Message) (d : ℕ) : Plan d :=
  if hd : 2^Nat.clog 2 d = d then direct D S A n x d hd else silent D S n x d

def charge (n : ℕ) (x : Message) (d : ℕ) :=
  if 2^Nat.clog 2 d = d then Simulator.time D S A n x d
  else Simulator.time D S inactiveVerifier n x 1

def time (C : Selector) (n : ℕ) (x : Message) (d : ℕ) := charge D S A n x d + C.charge d

theorem polynomial (C : Selector) :
    SourceSimulator.Polynomial (id : Subject → Subject) (fun A => time D S A C) := by
  apply C.total (time := charge D S)
  intro B
  obtain ⟨p,k,u⟩ := Simulator.polynomial D S B
  obtain ⟨q,l,v⟩ := Simulator.polynomial D S inactiveVerifier
  let I := ℕ × Message × ℕ
  let z := fun i : I => inputSize i.1 i.2.1 i.2.2
  have pass (n : ℕ) (x : Message) (d : ℕ) :
      Simulator.time D S inactiveVerifier n x 1 ≤ q * (inputSize n x d)^l := by
    refine (v n x 1).trans (Nat.mul_le_mul_left q (Nat.pow_le_pow_left ?_ l))
    simp [inputSize]
  obtain ⟨c,j,h⟩ := OwfCommit.SourceSimulator.sum_bound (z := z)
    (f := fun i => Simulator.time D S B i.1 i.2.1 i.2.2)
    (g := fun i => Simulator.time D S inactiveVerifier i.1 i.2.1 1)
    (fun _ => Nat.succ_pos _) ⟨p,k,fun _ => u _ _ _⟩ ⟨q,l,fun _ => pass _ _ _⟩
  refine ⟨c,j,fun n x d => le_trans ?_ (h (n,x,d))⟩
  unfold charge
  split
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_left _ _

def miss (n : ℕ) (X : TrueSample R) (hd : 2^Nat.clog 2 X.privateDim = X.privateDim) : ℝ :=
  readoutFailure D (Recorder.bank D (S.record A) n X.statement X.privateDim)
    H (S.algorithm A) X (Recorder.fit D (S.record A) n X.statement X.privateDim hd)

/--
Measure the failure probability in the branch selected by the public
dimension. The silent branch uses a one-dimensional auxiliary sample.
-/
def failure (n : ℕ) (X : TrueSample R) : ℝ :=
  if hd : 2^Nat.clog 2 X.privateDim = X.privateDim then miss D S A n X hd
  else miss D S inactiveVerifier n (sample X) one

end
end OwfCommit.PrivateDimension
