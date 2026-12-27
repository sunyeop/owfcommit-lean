import OwfCommit.Simulation.CompiledViews
import OwfCommit.Simulation.SimulatorCost

/-!
# Simulation on the original statement

The graph simulator receives the public reduction and a register encoding the statement.
Its program depends on the verifier. The running-time bound includes computing the graph
and preparing and discarding that register.
-/

namespace OwfCommit.SourceSimulator

open ArgumentReduction RelationExecution VerifierSimulation SimulatorCost
open scoped ENNReal
noncomputable section

/-- Fix the simulator chosen for each verifier. For each polynomial statement-length bound,
a negligible function controls all valid witnesses and joint initial states. -/
def SecureWith {R : Relation} (W : RelationViewModel) (P : BitProtocol)
    (choose : W.Verifier → W.Simulator) : Prop :=
  ∀ A C k, ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧ ∀ n (X : TrueSample R), X.statement.length ≤ C * (n+1)^k →
    (W.views P A (choose A) n X).traceDistance ≤ ε n

/-- Use the graph-size bound and the common private readout to transfer the guarantee for
the specified simulator compiler. -/
theorem of_graph {K R} (D : WitnessPreservingReduction K R) {V : ViewModel} {P : BitProtocol}
    (compile : V.Verifier → V.Simulator)
    (secure : ∀ (A : V.Verifier) (c l : ℕ), ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
      ∀ n (X : TrueInput), X.vertices ≤ c * (n+1)^l →
        (V.views P A (compile A) n X).traceDistance ≤ ε n) :
    SecureWith (R := R) (CompiledViews.model D V) P compile := by
  intro A C k
  obtain ⟨c,l,hv⟩ := D.target_polynomial_on_bound C k
  obtain ⟨ε, hε, h⟩ := secure A c l
  exact ⟨ε,hε,fun n X hx => (CompiledViews.traceDistance_le D P V A (compile A) n X).trans
    (h n _ (hv n X.statement hx))⟩

theorem compiled {K R} (D : WitnessPreservingReduction K R) {V P} {B : SenderSemantics}
    (I : SimulatorRealization V P) (hide : StatisticallyHiding B.execution P) :
    SecureWith (R := R) (CompiledViews.model D V) P I.compile :=
  of_graph D I.compile (I.compiled_secure hide)

/-- The security parameter, statement length and number of qubits needed for the private
dimension, plus one. -/
def inputSize (n : ℕ) (x : Message) (d : ℕ) := n + x.length + Nat.clog 2 d + 1

/-- The source clock charges for graph reduction, preparing and releasing
    the public statement register, and running the graph simulator. -/
structure WrapperClock {K R S} (D : WitnessPreservingReduction K R)
    (graphTime : S → (n h : ℕ) → HamiltonianProtocol.Graph h → ℕ → ℕ) where
  time : S → ℕ → Message → ℕ → ℕ
  tagCost : Message → ℕ
  tagBound : ∃ c, ∀ x, tagCost x ≤ c * (2*x.length+1)
  counts : ∀ s n x d, time s n x d ≤ K.graphTime D.program n x + tagCost x +
    graphTime s n (D.target n x).vertices (D.target n x).graph (d * StatementRegister.width x)

/-- Low-order bits of the public register, including its final zero bit. -/
def tagBits : Message → List Bool
  | [] => [false]
  | b :: x => true :: b :: tagBits x

theorem tagBits_length (x : Message) : (tagBits x).length = 2*x.length+1 := by
  induction x with
  | nil => rfl
  | cons b x ih => simp only [tagBits,List.length_cons,ih]; omega

/-- Adjoin each indicated basis bit to the lower end of a private basis label.
    A one is prepared by applying X to a fresh zero qubit. -/
def prepareBits : List Bool → ℕ → ℕ
  | [], j => j
  | b :: t, j => 2 * prepareBits t j + if b then 1 else 0

theorem prepareBits_pack (x : Message) (j : ℕ) :
    prepareBits (tagBits x) j = StatementRegister.pack x j := by
  induction x with
  | nil => simp [tagBits,prepareBits,StatementRegister.pack_nil]
  | cons b x ih =>
    rw [StatementRegister.pack_cons]
    cases b <;> simp [tagBits,prepareBits,ih,StatementRegister.digit] <;> omega

theorem prepareBits_embed (x : Message) {d} (k : Fin (d * StatementRegister.width x)) (j : Fin d) :
    CompiledViews.embed x d k j = if k.val = prepareBits (tagBits x) j.val then 1 else 0 := by
  rw [CompiledViews.embed_entry,prepareBits_pack]
  congr 1
  exact propext (Fin.ext_iff.trans (by rw [CompiledViews.statementIndex, StatementRegister.finProd_value]))

/-- Allocate a zero qubit and finally discard it for each bit, with one X for
    each nonzero bit. The reference register takes no part in these operations. -/
def registerCost (x : Message) : ℕ := 2 * (tagBits x).length + ((tagBits x).filter id).length

theorem registerCost_le (x : Message) : registerCost x ≤ 3 * (2*x.length+1) := by
  have h := List.length_filter_le (p := id) (l := tagBits x)
  rw [← tagBits_length]
  unfold registerCost
  omega

/-- Tally graph reduction, public-register preparation and discard, and the
    chronological graph simulator in the elementary register cost model. -/
def registerClock {K R S} (D : WitnessPreservingReduction K R)
    (graphTime : S → (n h : ℕ) → HamiltonianProtocol.Graph h → ℕ → ℕ) :
    WrapperClock D graphTime where
  time s n x d := K.graphTime D.program n x + registerCost x +
    graphTime s n (D.target n x).vertices (D.target n x).graph (d * StatementRegister.width x)
  tagCost := registerCost
  tagBound := ⟨3,registerCost_le⟩
  counts _ _ _ _ := le_rfl

/-- For each verifier, one polynomial bounds the simulator time on all statements, private
dimensions and security parameters. -/
def Polynomial {V S : Type} (compile : V → S) (time : S → ℕ → Message → ℕ → ℕ) :=
  ∀ A, ∃ c k : ℕ, ∀ n x d, time (compile A) n x d ≤ c * inputSize n x d ^ k

private theorem sum_bound {I : Type*} {z f g : I → ℕ} (hz : ∀ i, 1 ≤ z i)
    (hf : ∃ c k : ℕ, ∀ i, f i ≤ c * z i ^ k)
    (hg : ∃ c k : ℕ, ∀ i, g i ≤ c * z i ^ k) :
    ∃ c k : ℕ, ∀ i, f i + g i ≤ c * z i ^ k := by
  obtain ⟨a,k,ha⟩ := hf
  obtain ⟨b,l,hb⟩ := hg
  refine ⟨a+b,k+l,fun i => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add ((ha i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (hz i) (by omega))))
    ((hb i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (hz i) (by omega))))

/-- A polynomial clock for the graph simulator yields a polynomial clock for the entire
source computation. -/
theorem WrapperClock.polynomial {K R V S gt} {D : WitnessPreservingReduction K R}
    {compile : V → S} (L : WrapperClock D gt) (hgraph : SimulatorCost.Polynomial compile gt) :
    Polynomial compile L.time := by
  intro A
  obtain ⟨u,v,hu⟩ := D.vertexBound
  obtain ⟨a,k,ha⟩ := D.graphPolynomial
  obtain ⟨b,hb⟩ := L.tagBound
  obtain ⟨c,l,hc⟩ := hgraph A
  let I := ℕ × Message × ℕ
  let z (i : I) := inputSize i.1 i.2.1 i.2.2
  have hz (i : I) : 1 ≤ z i := by simp [z,inputSize]
  have base (i : I) : i.1+i.2.1.length+1 ≤ z i := by dsimp [z,inputSize]; omega
  have hs (i : I) : size i.1 (D.target i.1 i.2.1).vertices (i.2.2 * StatementRegister.width i.2.1) ≤
      (u+2)*z i^(v+1) := by
    have hsize := StatementRegister.padded_clog_le i.2.1 i.2.2
    have hver : (D.target i.1 i.2.1).vertices ≤ u*(z i)^v :=
      (hu i.1 i.2.1).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (base i) _))
    have hle : z i ≤ z i ^ (v+1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (hz i) (show 1 ≤ v+1 by omega)
    have hl : u*z i^v ≤ u*z i^(v+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (hz i) (by omega))
    rw [add_mul]
    calc
      _ ≤ (D.target i.1 i.2.1).vertices + 2*z i := by dsimp [size,z,inputSize]; omega
      _ ≤ _ := Nat.add_le_add (hver.trans hl) (Nat.mul_le_mul_left _ hle)
  have red : ∃ c k : ℕ, ∀ i : I, K.graphTime D.program i.1 i.2.1 ≤ c * z i ^ k :=
    ⟨a,k,fun i => (ha i.1 i.2.1).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (base i) _))⟩
  have tag : ∃ c k : ℕ, ∀ i : I, L.tagCost i.2.1 ≤ c * z i ^ k := by
    refine ⟨b*2,1,fun i => ?_⟩
    rw [pow_one,Nat.mul_assoc]
    exact (hb _).trans (Nat.mul_le_mul_left _ (by dsimp [z,inputSize]; omega))
  have graph : ∃ c k : ℕ, ∀ i : I, gt (compile A) i.1 (D.target i.1 i.2.1).vertices
      (D.target i.1 i.2.1).graph (i.2.2 * StatementRegister.width i.2.1) ≤ c * z i ^ k := by
    refine ⟨c*(u+2)^l,(v+1)*l,fun i => ?_⟩
    refine (hc _ _ _ _).trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hs i) l)).trans_eq ?_)
    rw [mul_pow,← pow_mul,Nat.mul_assoc]
  obtain ⟨p,q,h⟩ := sum_bound hz (sum_bound hz red tag) graph
  exact ⟨p,q,fun n x d => (L.counts _ n x d).trans (h (n,x,d))⟩

end
end OwfCommit.SourceSimulator
