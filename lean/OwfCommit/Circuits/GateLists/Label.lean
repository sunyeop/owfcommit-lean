import OwfCommit.Circuits.GateLists.LabelCost
import OwfCommit.Circuits.GateLists.LabelGame
import OwfCommit.Circuits.GateLists.LabelWire

/-!
# Uniform, reversible labels in the bit commitment game

There is one total word function for each device. Its time bound is
polynomial in the input length. The public bounded-prefix convention
also gives a polynomial bound in the security parameter. The physical
implementation computes and erases the label coherently in the actual
opening experiment. The public verification projector is supplied by
the challenger, exactly as in the original experiment.
-/
namespace OwfCommit.CircuitLabel

open FrontierCircuit (Device operator)
open UniformTuringMachine (Polynomial)
open SenderMachine (Query)
open StackProgramUnary (ones)
open WordAlgorithmGrowth (Poly)
open LengthNormalization (Secure)
open ProtocolConstructionEndpoint (protocol)
open ProverResponseLaw (insert)
open RewindCircuit (extend extend_mul)
open Matrix
open scoped ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 2500

/-- The same compiler works on the original public query and its
bounded version. The raw basis field always has exactly p bits. -/
theorem compile (A : Device) :
    ∃ f : Message → Message, Polynomial List.length id f ∧
      CircuitClassical.Computes f ∧
      ∀ (n : ℕ) (t : Transcript) (c : Message) (p : ℕ) (i : Fin (2^p)),
        f (packet n (Query.label n t c).encode i) =
          (A.denote.label n t c i.val).1 :: (A.denote.label n t c i.val).2 ∧
        f (publicWord A n t c ++ raw i) =
          (A.denote.label n t c i.val).1 :: (A.denote.label n t c i.val).2 := by
  refine ⟨evaluate A,polynomial A,CircuitClassical.compile _ (polynomial A),?_⟩
  intro n t c p i
  exact ⟨evaluate_label A n t c i,by rw [← wires_list,evaluate_wires]⟩

theorem reversible (A : Device) :
    ∃ L : Implementation A, Polynomial id ones L.layout ∧ Poly id L.cost ∧
      ∀ (n : ℕ) (t : Transcript) (c : Message) (p : ℕ),
        operator (L.forward n p) * insert (L.clean n t c p) = insert (L.written n t c p) ∧
        operator (L.reverse n p) * insert (L.written n t c p) = insert (L.clean n t c p) ∧
        ∀ i : Fin (2^p),
          (L.bit n p (L.written n t c p i), L.witness n p (L.written n t c p i)) =
            A.denote.label n t c i.val := by
  obtain ⟨L⟩ := implemented A
  refine ⟨L,L.generated,L.cost_poly,?_⟩
  intro n t c p
  refine ⟨L.compute n t c p,L.erase n t c p,?_⟩
  intro i
  rw [L.bit_at,L.witness_at]

namespace Implementation
variable {A : Device} (L : Implementation A) (n : ℕ) (t : Transcript)
    (c : Message) (p : ℕ) (P : BitProtocol)

def full (o : Option Bool) : Operator (2^L.size n p) :=
  operator (L.unload n t c p) * L.branch n t p P o * operator (L.load n t c p)

/-- With a zero-filled public register, the entire operation including
loading and clearing the packet is correct on every reference system. -/
theorem full_joint (o : Option Bool) (r : ℕ) (ρ : Operator (2^p*r)) :
    let K := extend r (L.full n t c p P o)
    let E := extend r (insert (L.blank n p))
    let J := extend r (original A n t c p P o)
    K * (E * ρ * Eᴴ) * Kᴴ = E * (J * ρ * Jᴴ) * Eᴴ := by
  dsimp only [full]
  have step := congrArg (extend r) (L.blank_branch n t c p P o)
  rw [extend_mul,extend_mul r (insert (L.blank n p)) _] at step
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,step,Matrix.mul_assoc _ _ _,
    ← Matrix.conjTranspose_mul,step,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem full_branch (o : Option Bool) (ρ : Operator (2^p)) :
    let K := L.full n t c p P o
    let E := insert (L.blank n p)
    let J := original A n t c p P o
    K * (E * ρ * Eᴴ) * Kᴴ = E * (J * ρ * Jᴴ) * Eᴴ := by
  dsimp only [full]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,L.blank_branch,Matrix.mul_assoc _ _ _,
    ← Matrix.conjTranspose_mul,L.blank_branch,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem full_result (m : Bool) (ρ : Operator (2^p)) :
    let E := insert (L.blank n p)
    branches (L.full n t c p P) m (E * ρ * Eᴴ) = E * L.result n t c p P m ρ * Eᴴ := by
  dsimp only
  rw [L.result_eq]
  cases m
  · exact L.full_branch n t c p P none ρ
  · simp only [branches,ite_true,Matrix.mul_add,Matrix.add_mul]
    rw [L.full_branch n t c p P (some true) ρ,L.full_branch n t c p P (some false) ρ]

end Implementation

/-- Both branches use the same unary generator, the same circuits,
and the same original distribution of histories, including aborts. -/
theorem binding {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f) (A : Device)
    (L : Implementation A) :
    L.Budget (protocol hf) ∧
    Negligible (fun n => ENNReal.ofReal |L.gap (protocol hf) n (fun _ => true)|) := by
  have original := (Device.binding_machine_iff _ (StringCommitment.length_poly
    (StringCommitment.public_protocol hf).rounds)).mpr (FixedExecution.collapse_binding hf)
  exact ⟨L.constructed hf,(Implementation.binding_iff _).mp original A L⟩

theorem security {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f) (A : Device) :
    ∃ L : Implementation A, Polynomial id ones L.layout ∧ L.Budget (protocol hf) ∧
      (∀ n live, L.gap (protocol hf) n live =
        (NativeSenderOpening.test (A.denote.sender n) (protocol hf) n live).signedGap
          (protocol hf) n) ∧
      Negligible (fun n => ENNReal.ofReal |L.gap (protocol hf) n (fun _ => true)|) := by
  obtain ⟨L⟩ := implemented A
  obtain ⟨price,secure⟩ := binding hf A L
  exact ⟨L,L.generated,price,L.gap_eq (protocol hf),secure⟩

end
end OwfCommit.CircuitLabel
