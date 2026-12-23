import NativeResponseSectors
import ProtocolCost
import PermutationDecoder
import ShiftedTargetHash
import V19HeavyParentInstrument

/-! A finite measured generator of a false statement and its correlated
prover workspace. The public edge index is sampled before the generator
is run, using a power of two that covers every generated graph. -/
namespace OwfCommit.V19NPGenerator
open ClassicalInteraction ArgumentReduction RelationExecution ProverInstruments
open V19HeavyParentInstrument SourceStopExecution HamiltonianProtocol ProverResponseLaw
open scoped Classical ENNReal
noncomputable section

abbrev Output (w : ℕ) := (l : Fin (w+1)) × Bits l.val

def statement {w : ℕ} (x : Output w) : Message := List.ofFn x.2

structure Generator (R : Relation) where
  width : ℕ
  memory : ℕ
  initial : State memory
  program : Program (Output width) memory
  falseOnSupport : ∀ t ∈ (Quantum.law program.instrument initial).support,
    ¬ HasWitness R (statement (program.report t))

namespace Generator
variable {R : Relation} (G : Generator R)

private abbrev μ := Quantum.law G.program.instrument G.initial

private def pathLaw : PMF (μ G).support :=
  (μ G).bindOnSupport fun t h => PMF.pure ⟨t,h⟩

private theorem pathLaw_val : (pathLaw G).map Subtype.val = μ G := by
  rw [PMF.map,← PMF.bindOnSupport_eq_bind,pathLaw,PMF.bindOnSupport_bindOnSupport]
  simp only [PMF.pure_bindOnSupport,Function.comp_apply,PMF.bindOnSupport_pure]

private def workspace {d : ℕ} (s : State d) : Workspace := ⟨d,s.density,s.positive,s.normalized⟩

private def sample (t : (μ G).support) : FalseSample R :=
  ⟨statement (G.program.report t.val),G.falseOnSupport t.val t.property,
    workspace (Quantum.posterior G.program.instrument G.initial t.val)⟩

def law : PMF (FalseSample R) := (pathLaw G).map (sample G)

/-- Forgetting the proof of falsity recovers the joint Born law, including
the unmeasured prover workspace conditioned on the same generator path. -/
theorem joint_law : (G.law.map fun x => (x.statement,x.prover)) =
    (G.program.run G.initial).map (fun (out,s) => (statement out,workspace s)) := by
  rw [law,Program.run,V19RecorderInstrument.measured,PMF.map_comp,PMF.map_comp,PMF.map_comp]
  let read := fun t : G.program.Path => (statement (G.program.report t), workspace (Quantum.posterior G.program.instrument G.initial t))
  calc
    _ = ((pathLaw G).map Subtype.val).map read := by rw [PMF.map_comp]; rfl
    _ = _ := congrArg (PMF.map read) (pathLaw_val G)

theorem finite : G.law.support.Finite := by
  rw [law,PMF.support_map]
  exact (Set.toFinite _).image _

theorem length_le {x : FalseSample R} (h : x ∈ G.law.support) : x.statement.length ≤ G.width := by
  rw [law,PMF.mem_support_map_iff] at h
  obtain ⟨t,_,rfl⟩ := h
  change (List.ofFn (G.program.report t.val).2).length ≤ _
  rw [List.length_ofFn]
  exact Nat.le_of_lt_succ (G.program.report t.val).1.isLt

end Generator

variable {K : ReductionModel} {R : Relation} (U : Family R)
  (generators : U.Program → ℕ → Generator R)

def install : Family R := { U with generate := fun A n => (generators A n).law }

variable (D : WitnessPreservingReduction K R)
  (width : ∀ A, ∃ C k : ℕ, ∀ n, (generators A n).width ≤ C*(n+1)^k)

/-- Constants for a public vertex bound, fixed independently of the
generator randomness and state. -/
private def vertexBound (A : U.Program) : {v : ℕ × ℕ //
    ∀ n (x : FalseSample R), x ∈ (generators A n).law.support →
      (D.target n x.statement).vertices ≤ v.1*(n+1)^v.2} :=
  Classical.choice (show Nonempty _ from by
    obtain ⟨C,k,w⟩ := width A
    obtain ⟨B,b,graph⟩ := D.target_polynomial_on_bound C k
    exact ⟨⟨(B,b),fun n x h => graph n x.statement (((generators A n).length_le h).trans (w n))⟩⟩)

def vertices (A : U.Program) (n : ℕ) : ℕ :=
  ((vertexBound U generators D width A).val.1+1)*(n+1)^(vertexBound U generators D width A).val.2

def coinCount (A : U.Program) (n : ℕ) := Nat.clog 2 ((vertices U generators D width A n)^2)

def slots (A : U.Program) (n : ℕ) := 2 ^ coinCount U generators D width A n

theorem slots_pos (A : U.Program) (n : ℕ) : 0 < slots U generators D width A n := by
  unfold slots
  positivity

theorem polynomial (A : U.Program) : ∃ k, ∀ᶠ n in Filter.atTop, slots U generators D width A n ≤ (n+1)^k := by
  let v := (vertexBound U generators D width A).val
  refine ⟨2*v.2+1,?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2*(v.1+1)^2)] with n hn
  have pos : 0 < vertices U generators D width A n := by unfold vertices; positivity
  have le := ShiftedTargetHash.paddedSize_le_twice (pow_pos pos 2)
  change slots U generators D width A n ≤ _
  calc
    _ ≤ 2*(vertices U generators D width A n)^2 := le
    _ = (2*(v.1+1)^2)*(n+1)^(2*v.2) := by
      simp only [vertices,v,mul_pow,← pow_mul, Nat.mul_comm (vertexBound U generators D width A).val.2 2]
      ring
    _ ≤ (n+1)*(n+1)^(2*v.2) := Nat.mul_le_mul_right _ (hn.trans (Nat.le_succ n))
    _ = _ := by rw [pow_succ,Nat.mul_comm]

theorem capacity (P : BitProtocol) (A : U.Program) (n : ℕ)
    {p : Prepared ((install U generators).machines.Memory A n) P n}
    (hp : p ∈ (before (install U generators) D A P n).support) :
    (edgeOrder p.graph.vertices).length ≤ slots U generators D width A n := by
  obtain ⟨x,hx,g⟩ := NativeResponseSectors.selected_graph (D := D) hp
  have bound := (vertexBound U generators D width A).property n x hx
  have hg : p.graph.vertices ≤ vertices U generators D width A n := by
    rw [g]
    exact bound.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  rw [ProtocolCost.edgeOrder_length]
  exact (ProtocolCost.card_edges_le _).trans ((Nat.pow_le_pow_left hg 2).trans (Nat.le_pow_clog (by decide : 1 < 2) _))

/-- Exactly uniform edge slots from fresh bits of public length. -/
theorem uniform_slot (A : U.Program) (n : ℕ) :
    (PMF.uniformOfFintype (Bits (coinCount U generators D width A n))).map
      (PermutationDecoder.binary _) = PMF.uniformOfFintype (Fin (2 ^ coinCount U generators D width A n)) :=
  PermutationDecoder.map_uniform _

end
end OwfCommit.V19NPGenerator
