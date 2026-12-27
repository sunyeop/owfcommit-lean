import OwfCommit.Strings.External.BridgeCircuit
import OwfCommit.Circuits.GateLists.GatesStringBudget

/-!
# Generated and externally provided string lengths

The replay circuit is chosen before any public schedule or polynomial upper
bound. If the length is given to the participants, its value may vary among
finitely many generated schedules without a computable rule for choosing
among them. This suffices for the guarantees in `Supplied`.
-/
namespace OwfCommit.CircuitPublicLength

open Filter LengthBridge
open WordAlgorithmGrowth (Poly const)
open ProtocolConstructionEndpoint (protocol)
open LengthNormalization (Secure)
open CircuitStringCommitment (NandGenerated NandBinding NandUniform Sender Budget)
open StringCommitment (Generated Correct Binding)
open StringHiding (Hiding)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600

variable {P : BitProtocol} {m : ℕ → ℕ} {ι : Type} [Finite ι]

/--
Correctness, hiding, binding and cost bounds with `m n` provided as public
input. The schedule need not itself be uniformly generated.
-/
structure Scheduled (P : BitProtocol) (m : ℕ → ℕ) : Prop where
  publicCost : PublicLengthCosts P m
  correct : Correct P m
  hidden : Hiding P m
  binding : Binding P m
  circuits : NandBinding P m
  budget : ∀ A : Sender m, NandUniform A → Budget P A

/--
One replay layout works for all polynomial upper bounds. Each sender has a
cost bound, and schedules eventually selected from a finite set of
generated lengths satisfy the full public-input guarantees.
-/
structure Supplied (P : BitProtocol) : Prop where
  correct : ∀ m, Correct P m
  replay : ∃ A : BatchNetwork P, ∀ L, Poly id L → PublicLengthCosts P L ∧
    UniformHiding P L ∧ ∃ bound : ℕ → ℕ, Poly id bound ∧ ∀ n l, l ≤ L n →
      (A.layout (publicWidth P n l)).wireCount ≤ bound n ∧
      A.writer.fuel (publicWidth P n l) ≤ bound n
  budget : ∀ m, Poly id m → ∀ A : Sender m, NandUniform A → Budget P A
  finite : ∀ {α : Type} [Finite α] (lengths : α → ℕ → ℕ),
    (∀ i, NandGenerated (lengths i)) → ∀ m, (∀ᶠ n in atTop, ∃ i, m n = lengths i n) →
    Scheduled P m

/--
An eventual pointwise choice among finitely many generated lengths is
polynomially bounded even without an algorithm for making the choice.
-/
theorem envelope (lengths : ι → ℕ → ℕ) (computed : ∀ i, Generated (lengths i))
    (cover : ∀ᶠ n in atTop, ∃ i, m n = lengths i n) : Poly id m := by
  let _ := Fintype.ofFinite ι
  have sum (s : Finset ι) : Poly id (fun n => ∑ i ∈ s, lengths i n) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using const (id : ℕ → ℕ) 0
    | @insert i s fresh ih =>
      have p : Poly id (lengths i) := StringCommitment.length_poly (computed i)
      simpa only [Finset.sum_insert fresh] using p.add ih
  obtain ⟨N,hN⟩ := eventually_atTop.1 cover
  apply ((sum Finset.univ).add (const id (∑ n ∈ Finset.range N, m n))).mono
  intro n
  by_cases e : N ≤ n
  · obtain ⟨i, hi⟩ := hN n e
    rw [hi]
    exact (Finset.single_le_sum (fun j _ => Nat.zero_le (lengths j n))
      (Finset.mem_univ i)).trans (Nat.le_add_right _ _)
  · have mem : n ∈ Finset.range N := Finset.mem_range.2 (lt_of_not_ge e)
    exact (Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) mem).trans (Nat.le_add_left _ _)

variable {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f)

/--
Combine a polynomial length bound and binding with the honest-party and
circuit guarantees for a provided length.
-/
theorem scheduled (poly : Poly id m) (bind : Binding (protocol hf) m) :
    Scheduled (protocol hf) m := by
  obtain ⟨correct,cost,hide⟩ := public_lengths hf poly
  exact ⟨cost,correct m,hide.specialize (fun _ => le_rfl),bind,
    (CircuitStringCommitment.nand_binding_iff _ _).mpr bind,
    fun _ a => CircuitStringCommitment.fixed_budget (StringCommitment.public_protocol hf) a poly⟩

theorem supplied : Supplied (protocol hf) := by
  obtain ⟨A,correct,run⟩ := public_lengths_circuit hf
  refine ⟨correct,⟨A,run⟩,fun _ poly _ a =>
    CircuitStringCommitment.fixed_budget (StringCommitment.public_protocol hf) a poly,?_⟩
  intro α inst lengths generated m cover
  have h := fun i => CircuitStringCommitment.nand_generated_iff.mp (generated i)
  exact scheduled hf (envelope lengths h cover) (binding_of_generated_cover
    (StringCommitment.public_protocol hf) (FixedExecution.commitment hf).2.2.2 lengths h cover)

/--
A strictly increasing schedule between `2*n+1` and `2*n+2` can satisfy all
public-input guarantees while admitting neither a uniform NAND generator
nor the efficiency guarantee that requires generation.
-/
theorem separation : ∃ m : ℕ → ℕ, StrictMono m ∧ (∀ n, 2*n+1 ≤ m n ∧ m n ≤ 2*n+2) ∧
    ¬NandGenerated m ∧ ¬StringCommitment.Efficient (protocol hf) m ∧ Scheduled (protocol hf) m := by
  obtain ⟨m,mono,le,miss,slow,_,_,_,bind⟩ := LengthBridge.separation hf
  have poly : Poly id m := ⟨2,1,fun n => by
    simp only [id,pow_one]
    have := (le n).2
    omega⟩
  exact ⟨m,mono,le,fun gen => miss (CircuitStringCommitment.nand_generated_iff.mp gen),slow,
    scheduled hf poly bind⟩

end
end OwfCommit.CircuitPublicLength
