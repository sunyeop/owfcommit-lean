import OwfCommit.Arguments.Reduction.GridNPLayout

/-! Each symbol is represented by one Boolean wire per alphabet entry. A
finite truth table suffices to reconstruct and update all symbols. -/
namespace OwfCommit.GridNP

open VerifierNetwork
noncomputable section

variable {α : Type} [DecidableEq α]

def indicator (a z : α) := decide (a = z)

theorem indicator_inj : Function.Injective (@indicator α _) := by
  intro a b h
  have e := congrFun h b
  simpa [indicator] using e

def extract (fallback : α) (v : Port α → Bool) (d : Direction) : α :=
  letI : Nonempty α := ⟨fallback⟩
  Function.invFun indicator (fun z => v (d,z))

theorem extract_eq (fallback : α) (v : Port α → Bool) (d : Direction) (a : α)
    (h : ∀ z, v (d,z) = indicator a z) : extract fallback v d = a := by
  let _ : Nonempty α := ⟨fallback⟩
  unfold extract
  rw [show (fun z => v (d,z)) = indicator a from funext h]
  exact Function.leftInverse_invFun indicator_inj a

def rule (S : System α) : Rule (Kind α) (Port α) :=
  fun k v =>
    let read := extract (S.init none) v
    match k with
    | .fixed z b => indicator (S.init b) z
    | .raw z => indicator (S.init (some (v (.here,z)))) z
    | .advance z first =>
      indicator (S.update first (read .top) (read .left) (read .here) (read .right)) z
    | .output => S.answer (read .here)

end
end OwfCommit.GridNP
