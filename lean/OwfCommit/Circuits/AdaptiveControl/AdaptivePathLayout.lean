import OwfCommit.Circuits.AdaptiveControl.AdaptivePathColumns

/-! At each call, put the fine outcome before the suffix of the path. The
suffix uses only the maximum remaining width for this prefix. This also
separates early termination from continuations with the same public reply. -/
namespace OwfCommit.AdaptivePath.Tree
open ClassicalInteraction Matrix RewindCircuit KrausEquality MatchedKrausError
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {Ω : Type} {d : ℕ}

def bits : Tree Ω d → ℕ
  | .leaf _ => 0
  | @step _ _ m _ next => Nat.clog 2 m + Finset.univ.sup (fun i => (next i).bits)

@[simp] theorem bits_leaf (o : Ω) : (leaf o : Tree Ω d).bits = 0 := rfl

theorem bits_step_le {m : ℕ} (K : Fin m → Operator d) (next : Fin m → Tree Ω d)
    (b : ℕ) (bound : ∀ i, (next i).bits ≤ b) : (step K next).bits ≤ Nat.clog 2 m + b :=
  Nat.add_le_add_left (Finset.sup_le (fun i _ => bound i)) _

theorem bits_bind_le {Ξ : Type} (T : Tree Ω d) (f : Ω → Tree Ξ d) (b : ℕ) (bound : ∀ o, (f o).bits ≤ b) :
    (T.bind f).bits ≤ T.bits + b := by
  induction T with
  | leaf o => simpa [bind] using bound o
  | @step m K next ih =>
    simp only [bind,bits,Nat.add_assoc]
    apply Nat.add_le_add_left
    apply Finset.sup_le
    intro i _
    exact (ih i).trans (Nat.add_le_add_right (Finset.le_sup (f := fun j => (next j).bits) (Finset.mem_univ i)) b)

private def slot {m : ℕ} {next : Fin m → Tree Ω d} (i : Fin m) (tail : Fin (2^(next i).bits)) :
    Fin (2^(Nat.clog 2 m + Finset.univ.sup (fun j => (next j).bits))) :=
  let head := Fin.castLE (Nat.le_pow_clog Nat.one_lt_two m) i
  let shift := Finset.le_sup (f := fun j => (next j).bits) (Finset.mem_univ i)
  Fin.cast (Nat.pow_add ..).symm (finProdFinEquiv (head,Fin.castLE (Nat.pow_le_pow_right (by decide : 0 < 2) shift) tail))

private theorem slot_injective {m : ℕ} {next : Fin m → Tree Ω d} {i j : Fin m}
    {p : Fin (2^(next i).bits)} {q : Fin (2^(next j).bits)}
    (h : slot (next := next) i p = slot j q) : i = j ∧ p.val = q.val := by
  unfold slot at h
  have pair := finProdFinEquiv.injective (Fin.cast_injective _ h)
  exact ⟨Fin.ext (congrArg (fun x => x.1.val) pair),congrArg (fun x => x.2.val) pair⟩

def address : (T : Tree Ω d) → T.Path ↪ Fin (2^T.bits)
  | .leaf _ => ⟨fun _ => 0,fun (a b : Unit) _ => Subsingleton.elim a b⟩
  | @step _ _ m _ next =>
    { toFun := fun ⟨i,p⟩ => slot (next := next) i ((next i).address p)
      inj' := by
        rintro ⟨i,p⟩ ⟨j,q⟩ same
        obtain ⟨rfl,values⟩ := slot_injective same
        have eq := (next i).address.injective (Fin.ext values)
        cases eq
        rfl }

/-- The empty rows of a padded register contribute zero to every branch. -/
def padded {ι : Type} [Fintype ι] {w : ℕ} (addr : ι ↪ Fin w) (K : ι → Operator d)
    (i : Fin w) : Operator d :=
  if h : ∃ p, addr p = i then K h.choose else 0

theorem padded_at {ι : Type} [Fintype ι] {w : ℕ} (addr : ι ↪ Fin w) (K : ι → Operator d) (p : ι) :
    padded addr K (addr p) = K p := by
  rw [padded,dite_eq_left ⟨p,rfl⟩]
  exact congrArg K (addr.injective (Classical.choose_spec (show ∃ q, addr q = addr p from ⟨p,rfl⟩)))

theorem padded_action {ι : Type} [Fintype ι] {w : ℕ} (addr : ι ↪ Fin w) (K : ι → Operator d) (σ : Operator d) :
    privateAction (padded addr K) σ = privateAction K σ := by
  change (∑ i : Fin w, _) = ∑ p : ι, _
  symm
  apply Finset.sum_of_injOn addr addr.injective.injOn
  · intro _ _
    exact Finset.mem_univ _
  · intro i _ missing
    have outside : ¬∃ p, addr p = i := by
      rintro ⟨p,rfl⟩
      exact missing ⟨p,Finset.mem_univ _,rfl⟩
    simp [padded,outside]
  · intro p _
    rw [padded_at]

/-- A path layout in the discarded physical register supplies the native
side of the comparison. Only the physical forward columns need approximation. -/
def certificate {T : Tree Bool d} {I : Instrument Bool d} (C : Circuit d)
    (addr : T.Path ↪ Fin C.finish.rank)
    (same : ∀ ρ : JointOperator d 1, I.branch true ρ = T.apply true ρ) :
    MatchedColumnSimulator.Columns I C where
  labels := C.finish.rank
  native := padded addr (T.selected true)
  compiled := matchedKraus C
  native_eq := fun _ _ => (T.private_eq true same _).trans (padded_action addr (T.selected true) _).symm
  compiled_eq := fun _ _ => rfl

end
end OwfCommit.AdaptivePath.Tree
