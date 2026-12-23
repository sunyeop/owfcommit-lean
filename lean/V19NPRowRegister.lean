import V19NPReachableRows

/-! A finite classical register for the complete graph report. Its lookup
rule reads only the row fields supplied by the native controller. -/
namespace OwfCommit.V19NPRowRegister

open ClassicalInteraction ArgumentReduction RelationExecution ProverInstruments
open HamiltonianProtocol V19NPReachableRows
open scoped Classical
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

structure Register (C : Type) where
  admits : Row C → Prop
  check : DecidablePred admits
  indices : Fintype {r // admits r}
  dim_pos : ∀ r, admits r → 0 < r.dim

namespace Register

variable {C : Type} (T : Register C)

abbrev Key := {r // T.admits r}

instance : Fintype T.Key := T.indices

def lookup (r : Row C) : Option T.Key :=
  @dite _ (T.admits r) (T.check r) (fun h => some ⟨r,h⟩) (fun _ => none)

theorem lookup_some (r : Row C) (h : T.admits r) : T.lookup r = some ⟨r,h⟩ := by
  unfold lookup
  exact dite_eq_left h

theorem lookup_none (r : Row C) (h : ¬ T.admits r) : T.lookup r = none := by
  unfold lookup
  exact dite_eq_right h

end Register

section Reachable

variable {K : ReductionModel} {R : Relation} (U : Family R) (D : WitnessPreservingReduction K R)
  (A : U.Program) (P : BitProtocol) (n : ℕ)
  (gens : U.Program → ℕ → V19NPGenerator.Generator R)

local notation "T" => table U D A P n gens

/-- Register exactly the classical reports found in the original support. -/
def reachable : Register (U.Control A n) where
  admits r := r ∈ T
  check := Classical.decPred _
  indices := inferInstanceAs (Fintype ↥T)
  dim_pos := dim_pos U D A P n gens

@[simp] theorem reachable_admits (r : Row (U.Control A n)) :
    (reachable U D A P n gens).admits r ↔ r ∈ T := Iff.rfl

theorem reachable_live (valid : PublicStop.Rule) (rounds : 0 < P.rounds n) (slot : ℕ)
    (x : Message) (G : GraphInstance) (j : ℕ) (t : Commitments G.vertices) {d : ℕ}
    (c : U.Control A n) (ρ : State d)
    (supported : some (.live x G j t ⟨d,c,ρ⟩) ∈ (V19NPStreamWire.selected U D A P n valid gens slot).support) :
    (reachable U D A P n gens).admits ⟨x,G,j,t,c,d⟩ :=
  mem_live U D A P n gens valid rounds slot x G j t c ρ supported

end Reachable

section Bounded

variable {C : Type} (encode : Row C ↪ List Bool) (w : ℕ)

private def codeEmbedding : {r : Row C // (encode r).length ≤ w ∧ 0 < r.dim} ↪ V19NPGenerator.Output w where
  toFun r := ⟨⟨(encode r.val).length,Nat.lt_succ_of_le r.property.1⟩,(encode r.val).get⟩
  inj' r s same := by
    apply Subtype.ext
    apply encode.injective
    have equal := congrArg V19NPGenerator.statement same
    change List.ofFn (encode r.val).get = List.ofFn (encode s.val).get at equal
    simpa only [List.ofFn_get] using equal

/-- Construct the row register from an injective binary codec and a
width bound on the observed classical fields. -/
def bounded : Register C where
  admits r := (encode r).length ≤ w ∧ 0 < r.dim
  check r := inferInstanceAs (Decidable ((encode r).length ≤ w ∧ 0 < r.dim))
  indices := Fintype.ofInjective (codeEmbedding encode w) (codeEmbedding encode w).injective
  dim_pos _ h := h.2

@[simp] theorem bounded_admits (r : Row C) :
    (bounded encode w).admits r ↔ (encode r).length ≤ w ∧ 0 < r.dim := Iff.rfl

private theorem output_card_lt (width : ℕ) : Fintype.card (V19NPGenerator.Output width) < 2^(width+1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  induction width with
  | zero => norm_num
  | succ width ih =>
    rw [Fin.sum_univ_castSucc,pow_succ]
    simp only [Fin.val_castSucc,Fin.val_last]
    omega

theorem bounded_card_lt : Fintype.card (bounded encode w).Key < 2^(w+1) := by
  let embed : (bounded encode w).Key ↪ V19NPGenerator.Output w := codeEmbedding encode w
  exact (Fintype.card_le_of_injective embed embed.injective).trans_lt (output_card_lt w)

theorem bounded_clog_le : Nat.clog 2 (Fintype.card (bounded encode w).Key) ≤ w+1 :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (bounded_card_lt encode w).le

end Bounded

section TableBound

variable {K : ReductionModel} {R : Relation} (U : Family R) (D : WitnessPreservingReduction K R)
  (A : U.Program) (P : BitProtocol) (n : ℕ)
  (gens : U.Program → ℕ → V19NPGenerator.Generator R)

/-- A capacity bound for the classical table follows from the widths of
its classical row codes and does not depend on the count of posteriors. -/
theorem table_clog_le (encode : Row (U.Control A n) ↪ List Bool) (w : ℕ)
    (fits : ∀ r ∈ table U D A P n gens, (encode r).length ≤ w) :
    Nat.clog 2 (table U D A P n gens).card ≤ w+1 := by
  let embed : ↥(table U D A P n gens) ↪ (bounded encode w).Key :=
    ⟨fun r => ⟨r.val,fits r.val r.property,dim_pos U D A P n gens r.val r.property⟩,
      fun a b same => Subtype.ext (congrArg (fun q : (bounded encode w).Key => q.val) same)⟩
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  have capacity := (Fintype.card_le_of_injective embed embed.injective).trans_lt (bounded_card_lt encode w)
  simpa only [Fintype.card_coe] using capacity.le

end TableBound
end
end OwfCommit.V19NPRowRegister
