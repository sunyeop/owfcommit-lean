import OwfCommit.Opening.OpeningNativeCanonical
import OwfCommit.Extraction.CHV.StartupRoutingWires

/-! The adaptive answer on its original wires, with a private spectator
and optional additional environment wires. -/
namespace OwfCommit.OpeningCommonLayoutPadding

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet CHVStartupWirePadding
open CHVStartupRoutingWires
open SharedOpening (Word)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors

private def castWord {a b : ℕ} (same : a = b) (g : List (Step gates a)) : List (Step gates b) := same ▸ g

@[simp] private theorem castWord_length {a b : ℕ} (same : a = b) (g : List (Step gates a)) :
    (castWord same g).length = g.length := by subst b; rfl

private theorem powWidth (p e : ℕ) : 2^p * 2^e = 2^(p+e) := (pow_add 2 p e).symm

private theorem paddedWidth (p e k : ℕ) : 2^((p+1+e)+k) = 2^(p+1) * 2^(e+k) := by
  rw [← pow_add, Nat.add_assoc (p+1)]

private def canonical (p e : ℕ) : Fin (2^p) ↪ Fin (2^p * 2^e) :=
  ⟨fun j => finProdFinEquiv (j,0),fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)⟩

/-- The added private spectator is always available to a borrowed-wire
operation, including when the original private register has zero wires. -/
@[reducible] def pad {p : ℕ} (W : Word (2^p) (2^p)) (k : ℕ) : Word (2^(p+1)) (2^(p+1)) where
  env := W.env+k
  blank := canonical (p+1) (W.env+k)
  gates := castWord (paddedWidth p W.env k)
    (padWord k (routeWord p 1 W.env (castWord (powWidth p W.env) W.gates)))

@[simp] theorem pad_length {p : ℕ} (W : Word (2^p) (2^p)) (k : ℕ) :
    (pad W k).gates.length = W.gates.length := by simp [pad]

@[simp] theorem pad_blank {p : ℕ} (W : Word (2^p) (2^p)) (k : ℕ) (j : Fin (2^(p+1))) :
    (pad W k).blank j = finProdFinEquiv (j,0) := rfl

@[reducible] def grow {p : ℕ} (W : Word (2^p) (2^p)) {e : ℕ} (fit : W.env ≤ e) : Word (2^(p+1)) (2^(p+1)) where
  env := e
  blank := canonical (p+1) e
  gates := castWord (congrArg (fun j => 2^(p+1) * 2^j) (Nat.add_sub_of_le fit))
    (pad W (e-W.env)).gates

@[simp] theorem grow_length {p : ℕ} (W : Word (2^p) (2^p)) {e : ℕ} (fit : W.env ≤ e) :
    (grow W fit).gates.length = W.gates.length := by
  change (castWord _ (pad W (e-W.env)).gates).length = _
  rw [castWord_length,pad_length]

@[simp] theorem grow_blank {p : ℕ} (W : Word (2^p) (2^p)) {e : ℕ} (fit : W.env ≤ e)
    (j : Fin (2^(p+1))) : (grow W fit).blank j = finProdFinEquiv (j,0) := rfl

/-- Preserve the recorded environment and append an arbitrary suffix. -/
def environment {d e : ℕ} (fit : d ≤ e) :
    Fin (2^d) × Fin (2^(e-d)) ≃ Fin (2^e) :=
  (pairBasis d (e-d)).trans (finCongr (congrArg (2^·) (Nat.add_sub_of_le fit)))

def liveEnvironment {d e : ℕ} (fit : d ≤ e) : Fin (2^d) ↪ Fin (2^e) where
  toFun s := environment fit (s,0)
  inj' _ _ h := congrArg Prod.fst ((environment fit).injective h)

theorem pair_value (p e : ℕ) (a : Fin (2^p)) (s : Fin (2^e)) :
    (pairBasis p e (a,s)).val = a.val * 2^e + s.val := by
  rw [pairBasis_apply,CanonicalFlagCoordinates.basis_append_val,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

private theorem inner_product (p e : ℕ) (a : Fin (2^p)) (s : Fin (2^e)) :
    Fin.cast (powWidth p e) (finProdFinEquiv (a,s)) = pairBasis p e (a,s) := by
  apply Fin.ext
  rw [pair_value]
  change s.val + 2^e*a.val = a.val*2^e+s.val
  ring

private theorem lifted_product (p e k : ℕ) (a : Fin (2^p)) (u : Fin 2)
    (s : Fin (2^e)) (v : Fin (2^k)) :
    Fin.cast (paddedWidth p e k) (pairBasis (p+1+e) k (pairBasis (p+1) e (pairBasis p 1 (a,u),s),v)) =
      finProdFinEquiv (pairBasis p 1 (a,u),pairBasis e k (s,v)) := by
  apply Fin.ext
  change (pairBasis (p+1+e) k (pairBasis (p+1) e (pairBasis p 1 (a,u),s),v)).val =
    (pairBasis e k (s,v)).val + 2^(e+k) * (pairBasis p 1 (a,u)).val
  rw [pair_value, pair_value (p+1), pair_value e, pow_add 2 e k]
  ring

noncomputable section
open scoped Classical

private theorem castWord_entry {a b : ℕ} (same : a = b) (g : List (Step gates a)) (i j : Fin a) :
    run (castWord same g) (Fin.cast same i) (Fin.cast same j) = run g i j := by subst b; rfl

theorem pad_entry {p : ℕ} (W : Word (2^p) (2^p)) (k : ℕ)
    (a a' : Fin (2^p)) (u u' : Fin 2) (s s' : Fin (2^W.env)) (v v' : Fin (2^k)) :
    run (pad W k).gates
      (finProdFinEquiv (pairBasis p 1 (a,u),pairBasis W.env k (s,v)))
      (finProdFinEquiv (pairBasis p 1 (a',u'),pairBasis W.env k (s',v'))) =
    if u = u' ∧ v = v' then run W.gates (finProdFinEquiv (a,s)) (finProdFinEquiv (a',s')) else 0 := by
  rw [← lifted_product p W.env k a u s v,← lifted_product p W.env k a' u' s' v']
  change run (castWord (paddedWidth p W.env k) (padWord k
    (routeWord p 1 W.env (castWord (powWidth p W.env) W.gates)))) _ _ = _
  rw [castWord_entry,run_pad_entry,run_route_entry,← inner_product p W.env a s,
    ← inner_product p W.env a' s',castWord_entry]
  by_cases hu : u = u' <;> by_cases hv : v = v' <;> simp [hu,hv]

theorem pad_columns {p : ℕ} (W : Word (2^p) (2^p)) (k : ℕ)
    (canonicalBlank : ∀ j, W.blank j = finProdFinEquiv (j,0))
    (a j : Fin (2^p)) (u u' : Fin 2) (s : Fin (2^W.env)) (v : Fin (2^k)) :
    (pad W k).columns (finProdFinEquiv (pairBasis p 1 (a,u),pairBasis W.env k (s,v)))
      (pairBasis p 1 (j,u')) =
    if u = u' ∧ v = 0 then W.columns (finProdFinEquiv (a,s)) j else 0 := by
  change (run (pad W k).gates * ProverResponseLaw.insert (pad W k).blank) _ _ = _
  rw [OwfCommit.NativeResponseSectors.multiply_insert,pad_blank]
  have zero : pairBasis W.env k (0,0) = 0 := by
    apply Fin.ext
    rw [pair_value]
    simp
  rw [← zero,pad_entry]
  have old : W.columns (finProdFinEquiv (a,s)) j =
      run W.gates (finProdFinEquiv (a,s)) (finProdFinEquiv (j,0)) := by
    change (run W.gates * ProverResponseLaw.insert W.blank) _ _ = _
    rw [OwfCommit.NativeResponseSectors.multiply_insert,canonicalBlank]
  rw [old]

private theorem prod_cast {p d e : ℕ} (same : d = e) (a : Fin (2^(p+1))) (s : Fin (2^d)) :
    Fin.cast (congrArg (fun j => 2^(p+1)*2^j) same) (finProdFinEquiv (a,s)) =
      finProdFinEquiv (a,Fin.cast (congrArg (2^·) same) s) := by
  subst e
  rfl

theorem grow_columns {p : ℕ} (W : Word (2^p) (2^p)) {e : ℕ} (fit : W.env ≤ e)
    (canonicalBlank : ∀ j, W.blank j = finProdFinEquiv (j,0))
    (a j : Fin (2^p)) (u u' : Fin 2) (s : Fin (2^W.env)) (v : Fin (2^(e-W.env))) :
    (grow W fit).columns (finProdFinEquiv (pairBasis p 1 (a,u),environment fit (s,v)))
      (pairBasis p 1 (j,u')) =
    if u = u' ∧ v = 0 then W.columns (finProdFinEquiv (a,s)) j else 0 := by
  change (run (grow W fit).gates * ProverResponseLaw.insert (grow W fit).blank) _ _ = _
  rw [OwfCommit.NativeResponseSectors.multiply_insert,grow_blank]
  have output := prod_cast (p := p) (Nat.add_sub_of_le fit) (pairBasis p 1 (a,u)) (pairBasis W.env (e-W.env) (s,v))
  change _ = finProdFinEquiv (pairBasis p 1 (a,u),environment fit (s,v)) at output
  have input := prod_cast (p := p) (Nat.add_sub_of_le fit) (pairBasis p 1 (j,u')) (0 : Fin (2^(W.env+(e-W.env))))
  change _ = finProdFinEquiv (pairBasis p 1 (j,u'),0) at input
  rw [← output,← input]
  change run (castWord _ (pad W (e-W.env)).gates) _ _ = _
  rw [castWord_entry]
  have h := pad_columns W (e-W.env) canonicalBlank a j u u' s v
  change (run (pad W (e-W.env)).gates * ProverResponseLaw.insert (pad W (e-W.env)).blank) _ _ = _ at h
  rw [OwfCommit.NativeResponseSectors.multiply_insert,pad_blank] at h
  exact h

end
end OwfCommit.OpeningCommonLayoutPadding
