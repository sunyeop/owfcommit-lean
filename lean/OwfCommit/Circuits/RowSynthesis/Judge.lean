import OwfCommit.Circuits.RowSynthesis.Post
import OwfCommit.Circuits.RowSynthesis.Codec

/-! A common readout formula for both kinds of row. The length of a
successful result depends only on the decoded sender coordinate. -/
namespace OwfCommit.RowSynthesisJudge

open HeavyParentInstrument RowOperatorSpec RowSynthesisCoin
open RowSynthesisFrames RowSynthesisPost RowSynthesisReform
open RowSynthesisPlaces (ready)
open RowSynthesisRepeat (zero)
open RowSynthesisProjection (Label)
open RecorderConstructionNode (Row carry)
open scoped Classical
noncomputable section
set_option maxRecDepth 2400
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {w d p j : ℕ} {Q : Type} {P : Bits w → Program (Option (Bool × Q)) d}
  (S : Setup P p j) (c : Coin) (n k pad : ℕ)
local notation "T" => total w c.bits n k
local notation "E" => env j T pad
local notation "Y" => Bits (w+1)

def judge (decode : Bits w → Bits j → Option Q) (use : Bool) (y : Y)
    (x : Bits E) : Option (Row Q w) :=
  let u := fields j T pad x
  let g := workspace j T pad x
  let l := selected w c n k u
  let z := found w c n k u
  if u = ready c n k (if use then z else zero _) (zero n) false l ∧ l.2.1 = some false then
    (decode l.1 g).map (fun q => (l.1,g S.reply,q,if use then z else y))
  else none

variable (decode : Bits w → Bits j → Option Q) (y : Bits (w+1)) (x : Bits (env j (total w c.bits n k) pad))

theorem normal :
    judge S c n k pad decode false y x =
      (regular S c n k pad decode x).map (carry y) := by
  simp only [judge,regular,RowSynthesisPost.read,Bool.false_eq_true,ite_false]
  split_ifs <;> first | rfl | (rw [Option.map_map]; rfl) | tauto

theorem switched :
    judge S c n k pad decode true y x = switching S c n k pad decode x := by
  simp only [judge,switching,RowSynthesisPost.read,ite_true]
  split_ifs <;> first | rfl | (rw [Option.map_map]; rfl) | tauto

theorem transfer (use : Bool) (R : Q → Prop) (ok : ∀ h a q, decode h a = some q → R q)
    (v : Row Q w) (eq : judge S c n k pad decode use y x = some v) : R v.2.2.1 := by
  dsimp only [judge] at eq
  split_ifs at eq <;> try contradiction
  all_goals
    obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp eq
    exact ok _ _ q hq

end
end OwfCommit.RowSynthesisJudge
