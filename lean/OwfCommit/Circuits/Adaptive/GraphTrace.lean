import OwfCommit.Circuits.Adaptive.GraphFamily
import OwfCommit.Circuits.Adaptive.SourceCost
import OwfCommit.Circuits.Adaptive.SenderCost
import OwfCommit.Circuits.Interactions.InteractionCost

/-!
# Cost trace of the measured graph prover

The request list is sampled from the original adaptive prover. The
source fixes an instance and the associated private state on a single
Born branch. The same execution supplies the bound on graph size and
the number of later circuit calls, even on early termination.
-/
namespace OwfCommit.CircuitAdaptiveGraph.Prover

open CircuitInteractionCost (Trace Request Packets)
open CircuitInteractionCost.Graph (calls)
open CircuitModel (family)
open WordAlgorithmGrowth
open SharedOpeningProgram (Query)
open ArgumentReduction RelationExecution HamiltonianProtocol
open SequentialSoundness (logSquaredRounds)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 560000
set_option maxRecDepth 2300

variable {K : ReductionModel} {R : Relation} (A : Prover R)
    (D : WitnessPreservingReduction K R) (P : BitProtocol) (n : ℕ)

theorem generated (s : FalseSample R) (mem : s ∈ (A.strategy.generate n).support) :
    s.statement.length ≤ A.source.width n ∧
    s.prover.dim = 2^A.later.data n ∧
    ¬ HasWitness R s.statement ∧ ¬ Hamiltonian (D.target n s.statement).graph := by
  exact ⟨(A.source.generate A.falseOnly n).length_le mem,A.dimension n s mem,
    s.falseInstance,generatedGraph_false D n s⟩

def maxInput (n : ℕ) := n + A.source.width n + 1

theorem input_poly : Poly id (maxInput A) :=
  ((self id).add A.source.width_poly).add (const id 1)

def vertices (n : ℕ) := D.vertexBound.choose * maxInput A n ^ D.vertexBound.choose_spec.choose

def setup (n : ℕ) := D.graphPolynomial.choose * maxInput A n ^ D.graphPolynomial.choose_spec.choose

theorem vertices_poly : Poly id (vertices A D) :=
  (const id _).mul ((input_poly A).pow _)

theorem setup_poly : Poly id (setup A D) :=
  (const id _).mul ((input_poly A).pow _)

theorem bounds (s : FalseSample R) (mem : s ∈ (A.strategy.generate n).support) :
    (D.target n s.statement).vertices ≤ vertices A D n ∧
    (edgeOrder (D.target n s.statement).vertices).length ≤ vertices A D n ^ 2 ∧
    K.graphTime D.program n s.statement ≤ setup A D n := by
  have width := (generated A D n s mem).1
  have le : n + s.statement.length + 1 ≤ maxInput A n := by unfold maxInput; omega
  have v : (D.target n s.statement).vertices ≤ vertices A D n :=
    (D.vertexBound.choose_spec.choose_spec n s.statement).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))
  refine ⟨v,?_,(D.graphPolynomial.choose_spec.choose_spec n s.statement).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))⟩
  rw [ProtocolCost.edgeOrder_length]
  exact (ProtocolCost.card_edges_le _).trans (Nat.pow_le_pow_left v _)

abbrev machines (R : Relation) := (family (Prover.strategy (R := R))).machines

def packets (x : Message) (G : GraphInstance) :
    Packets ((machines R).Memory A n) G.vertices where
  send j e earlier t s :=
    .invoke s.1 (Query.send n ⟨x,G,j,earlier,s.2.1,s.1⟩ e t).encode
  answer j t b s :=
    .invoke s.1 (Query.answer n ⟨x,G,j,t,s.2.1,s.1⟩ b).encode

def after (s : FalseSample R) :=
  (runs R).interact A P n s.statement (D.target n s.statement) s.prover

def branch (s : FalseSample R) : Trace (after A D P n s)
    (calls P n (D.target n s.statement).vertices) :=
  let x := s.statement
  let G := D.target n x
  let C := (machines R).prover A P n x G
  let init := (machines R).initialMemory A n x G s.prover
  let start := Request.observe (Query.start n ⟨x,G,0,fun _ => [],[],0⟩).encode
  (packets A n x G).execute C P n (WireSoundness.verifier P n G) init start (logSquaredRounds n)

def count (n : ℕ) :=
  1 + (1 + logSquaredRounds n * (vertices A D n ^ 2 * P.rounds n + 1))

theorem count_poly (p : Poly id P.rounds) : Poly id (count A D P) := by
  have k : Poly id logSquaredRounds := ⟨1,2,fun i => by
    rw [one_mul]
    exact SequentialSoundness.logSquaredRounds_le i⟩
  have one := const (id : ℕ → ℕ) 1
  exact one.add (one.add (k.mul ((((vertices_poly A D).pow 2).mul p).add one)))

def joint : PMF (FalseSample R × Bool) :=
  (A.strategy.generate n).bind fun s => (after A D P n s).map fun b => (s,b)

theorem erased :
    (joint A D P n).map Prod.snd = (runs R).experiment D P A n := by
  rw [joint,PMF.map_bind]
  change _ = (A.strategy.generate n).bind (after A D P n)
  congr 1
  funext s
  rw [PMF.map_comp]
  exact PMF.map_id _

def trace : Trace (joint A D P n) (count A D P n) :=
  (Trace.once (A.strategy.generate n) .boot).supported
    (size := fun s => calls P n (D.target n s.statement).vertices)
    (fun s => (branch A D P n s).map (fun b => (s,b)))
    (fun s hs => Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (bounds A D n s hs).2.1) _)) _)

theorem result :
    (trace A D P n).law.map (fun z => z.1.2) =
      (runs R).experiment D P A n := by
  rw [← erased]
  conv_rhs => rw [← (trace A D P n).erase,PMF.map_comp]
  rfl

theorem sample (z : (FalseSample R × Bool) × List Request)
    (h : z ∈ (trace A D P n).law.support) :
    z.1.1 ∈ (A.strategy.generate n).support := by
  have mem : z.1 ∈ (joint A D P n).support := by
    rw [← (trace A D P n).erase]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z,h,rfl⟩
  obtain ⟨s,hs,H⟩ := (PMF.mem_support_bind_iff _ _ _).mp mem
  obtain ⟨b,_,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp H
  rw [← eq]
  exact hs

end
end OwfCommit.CircuitAdaptiveGraph.Prover
