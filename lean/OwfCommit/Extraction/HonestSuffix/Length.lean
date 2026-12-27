import OwfCommit.Extraction.HonestSuffix.Loop
import OwfCommit.Extraction.HonestSuffix.Tape

/-! The row buffer has exactly the required length on every successful
controller history, even for zero-width slots. -/
namespace OwfCommit.HonestSuffixLength

open ClassicalInteraction
open HonestSuffixLoop (Stage State tick act emit run)
open HonestSuffixTape (width)
open ResponseSamplerLoop (atTick update)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {Q : Type} {p k : ℕ} (B : Stage Q p k)

theorem step (c pos : ℕ) (u : State Q) (h : List (Bits k)) {s : Message} {q : Q}
    (success : (act B c pos u).output h = some (s,q)) :
    ∃ t v, u = some (t,v) ∧ s.length = t.length + c + 1 := by
  rcases u with _ | ⟨t,v⟩
  · contradiction
  let x := (HonestSuffixCoins.draw p k c).output (h.take 1)
  let y := (B pos v (InteractiveHashing.encodeRow pos x)).output (h.drop 1)
  change emit t x y = some (s,q) at success
  refine ⟨t,v,rfl,?_⟩
  cases e : y with
  | none => rw [e] at success; contradiction
  | some z =>
    rw [e,emit,Option.map_some] at success
    have hs := congrArg Prod.fst (Option.some.inj success)
    dsimp only at hs
    rw [← hs,List.length_append,List.length_append,List.length_ofFn,List.length_singleton]
    omega

theorem portion (m w pos : ℕ) (q : Q) (h : List (Bits k)) (i : ℕ) (hi : i ≤ m)
    {s : Message} {v : Q}
    (success : atTick (some ([],q)) 3 (tick B m w pos) h i = some (s,v)) :
    s.length + width (m-i) w = width m w := by
  induction i generalizing s v with
  | zero =>
    have eq := congrArg Prod.fst (Option.some.inj success)
    change [] = s at eq
    rw [← eq,List.length_nil,Nat.zero_add,Nat.sub_zero]
  | succ i ih =>
    rw [update] at success
    obtain ⟨t,u,g,hs⟩ := step B (w+(m-(i+1))) (pos+i)
      (atTick (some ([],q)) 3 (tick B m w pos) h i) _ success
    have prev := ih (by omega) g
    rw [show m-i = m-(i+1)+1 by omega,width] at prev
    omega

theorem complete (m w pos : ℕ) (q : Q) (h : List (Bits k)) (eq : h.length = m*3)
    {s : Message} {v : Q} (success : (run B m w pos (some ([],q))).output h = some (s,v)) :
    s.length = width m w := by
  have ok := (ResponseSamplerLoop.done (some ([],q)) 3 (tick B m w pos) h m eq).trans success
  simpa only [Nat.sub_self,width,Nat.add_zero] using portion B m w pos q h m le_rfl ok

end
end OwfCommit.HonestSuffixLength
