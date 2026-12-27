import OwfCommit.Circuits.Interactions.InteractionCostGraph
import OwfCommit.Circuits.GateLists.NandProver

/-!
# A graph prover trace with its actual generated statement and state

Retain the sample in the cost analysis. Its generator bound supplies a
single public bound on vertices, edges and reduction time. The trace runs
the original protocol with the generated workspace and the actual target,
including branches that terminate inside a commitment.
-/

namespace OwfCommit.CircuitInteractionCost.Graph

open CircuitModel (Network NandProver family)
open WordAlgorithmGrowth
open SharedOpeningProgram (Query)
open ArgumentReduction RelationExecution HamiltonianProtocol
open SequentialSoundness (logSquaredRounds)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 560000
set_option maxRecDepth 2300

variable {K : ReductionModel} {R : Relation} (A : NandProver R)
    (D : WitnessPreservingReduction K R) (P : BitProtocol) (n : ℕ)

theorem generated (s : FalseSample R) (mem : s ∈ (A.strategy.generate n).support) :
    s.statement.length ≤ A.network.reader.limit n ∧
    s.prover.dim = 2^(A.network.denote.source n).bits ∧
    ¬ HasWitness R s.statement ∧ ¬ Hamiltonian (D.target n s.statement).graph := by
  let G := A.network.denote.generate A.falseOnly n
  have h : s ∈ G.law.support := mem
  refine ⟨G.length_le h,?_,s.falseInstance,generatedGraph_false D n s⟩
  rw [NPGenerator.Generator.law,PMF.mem_support_map_iff] at h
  obtain ⟨_,_,rfl⟩ := h
  rfl

def maxInput (n : ℕ) := n + A.network.reader.limit n + 1

theorem input_poly : Poly id (maxInput A) :=
  ((self id).add (Network.limit_poly A.network.reader)).add (const id 1)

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

abbrev machines (R : Relation) := (family (NandProver.strategy (R := R))).machines

def packets (x : Message) (G : GraphInstance) :
    Packets ((machines R).Memory A n) G.vertices where
  send j e earlier t s :=
    .invoke s.1 (Query.send n ⟨x,G,j,earlier,s.2.1,s.1⟩ e t).encode
  answer j t b s :=
    .invoke s.1 (Query.answer n ⟨x,G,j,t,s.2.1,s.1⟩ b).encode

def after (s : FalseSample R) :=
  (NandProver.runs R).interact A P n s.statement (D.target n s.statement) s.prover

def calls (h : ℕ) :=
  1 + logSquaredRounds n * ((edgeOrder h).length * P.rounds n + 1)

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

theorem experiment :
    (joint A D P n).map Prod.snd = (NandProver.runs R).experiment D P A n := by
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
      (NandProver.runs R).experiment D P A n := by
  rw [← experiment]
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
end OwfCommit.CircuitInteractionCost.Graph
