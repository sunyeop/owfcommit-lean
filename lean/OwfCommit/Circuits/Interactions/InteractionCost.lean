import OwfCommit.Circuits.Interactions.InteractionCostBit
import OwfCommit.Circuits.Interactions.InteractionCostProver

/-!
# Total resource bounds for adaptive sender and prover networks

One set of NAND selectors works for all security parameters. The bit
bound includes all live exchanges and the terminal operations. The graph
bound includes measured generation, the actual public reduction clock,
the initial graph control, all nested commitments and the challenge answers.
All inequalities hold on the support, before averaging any randomness.
-/

namespace OwfCommit.CircuitInteractionCost.Graph

open CircuitModel (NandProver)
open CircuitSelector (Source Tables)
open WordAlgorithmGrowth
open LengthNormalization (Secure)
open ProtocolConstructionEndpoint (protocol)
open ArgumentReduction RelationExecution HamiltonianProtocol

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 640000
set_option maxRecDepth 2550

variable {K : ReductionModel} {R : Relation} (A : NandProver R)
    (D : WitnessPreservingReduction K R) (P : BitProtocol) (T : Tables)

abbrev Record (R : Relation) := (FalseSample R × Bool) × List Request

/-- The first call belongs to the generator. All the remaining calls
are taken from the branch of the very same sampled workspace. -/
theorem split (n : ℕ) (z : Record R) (hz : z ∈ (trace A D P n).law.support) :
    ∃ events, (z.1.2,events) ∈ (branch A D P n z.1.1).law.support ∧
      z.2 = Request.boot :: events := by
  obtain ⟨x,hx,hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  obtain ⟨s,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  obtain ⟨y,hbranch,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  obtain ⟨⟨b,l⟩,hl,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbranch
  exact ⟨l,hl,rfl⟩

theorem actual_count (n : ℕ) (z : Record R) (hz : z ∈ (trace A D P n).law.support) :
    z.2.length ≤ 1 + calls P n (D.target n z.1.1.statement).vertices := by
  obtain ⟨l,hl,eq⟩ := split A D P n z hz
  rw [eq,List.length_cons,Nat.add_comm]
  exact Nat.add_le_add_left ((branch A D P n z.1.1).count _ hl) _

def budget (n : ℕ) :=
  setup A D n + count A D P n * allowance A.network T n

theorem budget_poly (H : T.Implements (Source.network A.network)) (p : Poly id P.rounds) :
    Poly id (budget A D P T) :=
  (setup_poly A D).add ((count_poly A D P p).mul (allowance_poly A.network T H))

/-- The cost includes the reduction on the statement actually reported
by the source. Its time is charged in the given reduction model. -/
def spent (n : ℕ) (z : Record R) :=
  K.graphTime D.program n z.1.1.statement + work A.network T n z.2

theorem execution (n : ℕ) (z : Record R) (hz : z ∈ (trace A D P n).law.support) :
    let s := z.1.1
    let G := D.target n s.statement
    s.statement.length ≤ A.network.reader.limit n ∧
    s.prover.dim = 2^(A.network.denote.source n).bits ∧
    ¬ HasWitness R s.statement ∧ ¬ Hamiltonian G.graph ∧
    G.vertices ≤ vertices A D n ∧
    z.2.length ≤ 1 + calls P n G.vertices ∧
    z.2.length ≤ count A D P n ∧ spent A D T n z ≤ budget A D P T n := by
  have mem := sample A D P n z hz
  obtain ⟨len,dim,bad,graph⟩ := generated A D n _ mem
  obtain ⟨v,_,time⟩ := bounds A D n _ mem
  exact ⟨len,dim,bad,graph,v,actual_count A D P n z hz,(trace A D P n).count z hz,
    Nat.add_le_add time ((trace A D P n).total A.network T n z hz)⟩

structure Efficient : Prop where
  generate : Poly id A.network.reader.limit
  vertices : Poly id (Graph.vertices A D)
  calls : Poly id (count A D P)
  polynomial : Poly id (budget A D P T)
  correct : ∀ n, (trace A D P n).law.map (fun z => z.1.2) =
      (NandProver.runs R).experiment D P A n
  worst : ∀ n z, z ∈ (trace A D P n).law.support → spent A D T n z ≤ budget A D P T n

theorem total (p : Poly id P.rounds) :
    ∃ (T : Tables) (H : T.Implements (Source.network A.network)),
      H.replace A.network.denote = A.network.denote ∧ Efficient A D P T := by
  obtain ⟨T,H,e⟩ := CircuitSelector.network A.network
  refine ⟨T,H,e,A.network.reader.limit_poly,vertices_poly A D,count_poly A D P p,
    budget_poly A D P T H p,result A D P,?_⟩
  intro n z hz
  exact (execution A D P T n z hz).2.2.2.2.2.2.2

theorem constructed {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f) :
    ∃ (T : Tables) (H : T.Implements (Source.network A.network)),
      H.replace A.network.denote = A.network.denote ∧ Efficient A D (protocol hf) T :=
  total A D _ (StringCommitment.length_poly (StringCommitment.public_protocol hf).rounds)

end
end OwfCommit.CircuitInteractionCost.Graph

namespace OwfCommit.CircuitInteractionCost.Input

open CircuitModel (Interface Network interface_ext)
open CircuitSelector (Tables Source)
open WordAlgorithmGrowth

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

variable (B : Network) {T : Tables}

/-- A common finite prefix suffices for the quantum selector and for
the observer even when the latter appends a measurement outcome. -/
def length (n : ℕ) := B.gates.limit n + B.reader.limit n

theorem polynomial : Poly id (length B) := B.gates.limit_poly.add B.reader.limit_poly

theorem key (n d : ℕ) (w : Message) :
    (Source.network B).key ⟨n,d,w.take (length B n)⟩ = (Source.network B).key ⟨n,d,w⟩ := by
  refine Source.key_agree _ n d d _ _ rfl ?_
  have le : B.gates.limit n ≤ length B n := Nat.le_add_right ..
  change (w.take (length B n)).take (B.gates.limit n) = w.take (B.gates.limit n)
  rw [List.take_take,min_eq_left le]

theorem read (n : ℕ) (w u : Message) :
    B.denote.read n (w.take (length B n) ++ u) = B.denote.read n (w ++ u) := by
  by_cases h : w.length ≤ length B n
  · rw [List.take_of_length_le h]
  have le : B.reader.limit n ≤ length B n := Nat.le_add_left ..
  have a : B.reader.limit n ≤ w.length := by omega
  have b : B.reader.limit n ≤ (w.take (length B n)).length := by
    rw [List.length_take]
    exact le_min le a
  rw [← B.read_take n (_ ++ u),← B.read_take n (w ++ u),
    List.take_append_of_le_length b,List.take_append_of_le_length a,
    List.take_take,min_eq_left le]

def limited (H : T.Implements (Source.network B)) : Interface where
  cap := B.denote.cap
  source := H.startup
  load n d w := H.invoke n d (w.take (length B n))
  read n w := B.denote.read n (w.take (length B n))
  bound _ _ := B.denote.bound _ _

/-- Capping the input before both actual selector and reader calls
preserves the entire interface on every packet, including malformed ones. -/
theorem exact (H : T.Implements (Source.network B)) : limited B H = B.denote := by
  refine interface_ext rfl (funext H.initialize_eq) ?_ ?_
  · funext n d w
    change H.invoke _ _ _ = _
    rw [H.invoke_eq]
    have run : B.output n (w.take (length B n)) = B.output n w := by
      unfold Network.output
      have le : B.gates.limit n ≤ length B n := Nat.le_add_right ..
      rw [B.gates.run_agree n (w := w.take (length B n)) (v := w)
        (by rw [List.take_take,min_eq_left le])]
    change CircuitModel.call _ _ (B.output n (w.take (length B n))) = _
    rw [run]
    rfl
  · funext n w
    change B.denote.read n (w.take (length B n)) = B.denote.read n w
    simpa only [List.append_nil] using read B n w []

/-- The graph generator appends exactly one bit per measured environment
wire to the source query. Its report includes the statement length. -/
theorem graph_source (n : ℕ) (i : Fin (2^(B.denote.source n).port.env)) :
    (B.denote.sourceInput n i).length ≤ n + B.gates.limit n + 3 ∧
    NPGenerator.statement ((B.denote.sourceMeasure n).report i) =
      B.denote.read n (B.denote.sourceInput n i) := by
  refine ⟨?_,B.denote.report_eq n i⟩
  have width := source_width B n
  simp only [Interface.sourceInput,SharedOpeningProgram.Query.encode,GateStream.unary,
    List.length_cons,List.length_append,List.length_replicate,List.length_ofFn,List.length_nil]
  omega

end
end OwfCommit.CircuitInteractionCost.Input
