import V19EmitProofBallot
import V19EmitProofMirror
import V19EmitProofProgram

/-! Concrete response word. The prepared column and controlled
reflections use exactly the same addressed row operation. The
response has no auxiliary grid, so its grid step is empty. -/
namespace OwfCommit.V19EmitProofAnswer

open Matrix SimulatorCost V19DecodeProofWalk V19FiniteGateSet
open V19HeavyParentInstrument V19EmitProofField V19EmitProofFrames
open V19EmitProofWiring V19EmitProofLenses V19EmitProofLabels
open V19EmitProofCoin V19EmitProofPulse V19EmitProofPorts
open V19EmitProofCalls V19EmitProofPlaces V19EmitProofBallot
open V19EmitProofHistory (Tests)
open V19EmitProofProgram (Body)
open V19EmitProofWalsh (Field)
open V19EmitProofProjection (Label)
open V19EmitProofEnabled (around step)
open V19EmitProofHadamard (choice)
open V19EmitProofRepeat (zero)
open V19EmitProofProbe (reflect walk)
open V19EmitProofClean (Code)
open V19RowProofSpec (Setup)
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

section
variable (p j w : ℕ) (c : Coin) (n k pad : ℕ)

def mixLabel := V19EmitProofWalsh.wires (coordinates p j pad (active w c.bits n k))
def mixChoice := V19EmitProofWalsh.wires (coordinates p j pad (selector w c.bits n k))
def mixVote (i : Fin n) := [stepOf (.h (coordinates p j pad (votes w c.bits n k) i))]

def reflectLabel (i : Fin n) :=
  around (backward (mixLabel p j w c n k pad))
    ((clearLabel p j w c n k (enableVote p j w c n k i)).word pad)

def reflectChoice (i : Fin n) :=
  around (backward (mixChoice p j w c n k pad))
    ((clearChoice p j w c n k (enableVote p j w c n k i)).word pad)

end

variable {w d p j : ℕ} {Q : Type} {P : Bits w → Program (Option (Bool × Q)) d}
  (S : Setup P p j) (c : Coin) (n k pad : ℕ)
local notation "D" => V19CHVFullSpaceNode.dim P
local notation "L" => Label w c
local notation "Y" => Bits (w+1)
local notation "A₁" => Fin D × L
local notation "A₂" => (Fin D × L) × Bool
local notation "W" => p+j+total w c.bits n k+2+pad

def send := body S pad (row w c.bits n k)

def seed := mixLabel p j w c n k pad ++ send S c n k pad

def controlled (o : Option Y) (i : Fin n) :=
  V19EmitProofMirror.response (send S c n k pad)
    ((check S c n k o (enableVote p j w c n k i)).word pad)
    (reflectLabel p j w c n k pad i)

def filter (o : Option Y) : Code W n where
  prepare := mixChoice p j w c n k pad
  test i := step (mixVote p j w c n k pad i) (controlled S c n k pad o i)
    (reflectChoice p j w c n k pad i)
  grid := []
  phase := (ballot p j w c n k).word pad

def program (o : Option Y) : Body W n :=
  ⟨seed S c n k pad,filter S c n k pad o⟩

theorem label_field (y : Y) (u : Bits n) (s : Bool) (i : Fin D) :
    Field (coordinates p j pad (active w c.bits n k))
      (fun x => panel S pad (ready c n k y u s ((label w c).symm x)) i) := by
  simp only [ready,Equiv.apply_symm_apply]
  exact window S pad _ _ (active_field _ _ _ _ _ _ _) i

theorem choice_field (y : Y) (u : Bits n) (x : A₁) :
    Field (coordinates p j pad (selector w c.bits n k))
      (fun a => coinPanel S c n k pad y u (bit.symm a) x) :=
  window S pad _ _ (selector_field _ _ _ _ _ _) _

theorem vote_field (y : Y) (a : A₂) :
    Field (coordinates p j pad (votes w c.bits n k))
      (fun u => live S c n k pad y () u a) :=
  window S pad _ _ (votes_field _ _ _ _ _ _) _

theorem label_inj (y : Y) (u : Bits n) (s : Bool) :
    Function.Injective (coinPanel S c n k pad y u s) := by
  rintro ⟨i,l⟩ ⟨b,m⟩ eq
  obtain ⟨a,h⟩ := inject S pad eq
  exact Prod.ext a ((label w c).injective (unpack_eq h).1)

theorem choice_inj (y : Y) (u : Bits n) :
    Function.Injective (live S c n k pad y () u) := by
  intro a b eq
  have h : ((a,u),()) = ((b,u),()) := answer_inj S c n k pad y eq
  exact (Prod.mk.inj (Prod.mk.inj h).1).1

theorem sender (y : Y) (u : Bits n) (s : Bool) :
    let E := place (coinPanel S c n k pad y u s)
    Moves (send S c n k pad) E E (Matrix.blockDiagonal (V19EmitProofProjection.row P c)) := by
  let e := fun l : L => place (panel S pad (ready c n k y u s l))
  refine Moves.group (e := e) (f := e) ?_
  intro l
  have h := applies S pad (ready c n k y u s l) (row w c.bits n k)
  rw [row_ready] at h
  exact h

theorem start (y : Y) :
    Moves (seed S c n k pad) (place (bare S c n k pad y))
      (ports fun l => place (offer S c n k pad y l)) (V19EmitProofProjection.prepare P c) := by
  have h := V19EmitProofFair.prepare (label w c)
    (fun l => offer S c n k pad y l) _ (label_field S c n k pad y (zero n) false)
  have eq : offer S c n k pad y ((label w c).symm fun _ => false) = bare S c n k pad y := by
    simp only [offer,ready,Equiv.apply_symm_apply]
    rfl
  rw [eq] at h
  exact h.thenDo (sender S c n k pad y (zero n) false)

theorem start_choice (y : Y) (u : Bits n) :
    Moves (mixChoice p j w c n k pad)
      (place (coinPanel S c n k pad y u false))
      (place (live S c n k pad y () u)) (V19EmitProofBank.fair (A₁) Bool) :=
  V19EmitProofFair.prepare bit (coinPanel S c n k pad y u) _ (choice_field S c n k pad y u)

variable (room : Enough S c n k pad)

include room in
theorem reflect_label (y : Y) (i : Fin n) (u : Bits n) (s : Bool) :
    let E := place (coinPanel S c n k pad y u s)
    Moves (reflectLabel p j w c n k pad i) E E
      (choice (reflect (V19EmitProofBank.fair (Fin D) L)) (u i && s)) :=
  V19EmitProofFair.mix (label w c) (fun l => panel S pad (ready c n k y u s l)) _
    (label_field S c n k pad y u s) (label_inj S c n k pad y u s)
    (clear S c n k pad room y i u s)

include room in
theorem reflect_choice (y : Y) (i : Fin n) (u : Bits n) :
    let E := place (live S c n k pad y () u)
    Moves (reflectChoice p j w c n k pad i) E E
      (choice (reflect (V19EmitProofBank.fair (A₁) Bool)) (u i)) :=
  V19EmitProofFair.mix bit (coinPanel S c n k pad y u) _
    (choice_field S c n k pad y u) (choice_inj S c n k pad y u)
    (selector_clear S c n k pad room y i u)

include room in
theorem action (o : Option Y) (y : Y) (i : Fin n) (u : Bits n) :
    let E := place (live S c n k pad y () u)
    Moves (controlled S c n k pad o i) E E
      (choice (Matrix.blockDiagonal (V19EmitProofProjection.pair P c (o.getD y)).oracle) (u i)) :=
  V19EmitProofMirror.response_gate P c (o.getD y) (fun s => place (coinPanel S c n k pad y u s))
    (send S c n k pad) ((check S c n k o (enableVote p j w c n k i)).word pad)
    (reflectLabel p j w c n k pad i) (u i) (sender S c n k pad y u)
    (accept S c n k pad room o y i u) (reflect_label S c n k pad room y i u)

include room in
theorem tests (o : Option Y) (y : Y) :
    Tests (walk (Matrix.blockDiagonal (V19EmitProofProjection.pair P c (o.getD y)).oracle)
      (V19EmitProofBank.fair (A₁) Bool)) (fun u => place (live S c n k pad y () u))
      (filter S c n k pad o).test := by
  refine V19EmitProofEnabled.tests (h := mixVote p j w c n k pad)
    (body := controlled S c n k pad o) (mix := reflectChoice p j w c n k pad)
    ?_ (action S c n k pad room o y) (reflect_choice S c n k pad room y)
  intro i u
  exact bit_move (fun b => live S c n k pad y () (Function.update u i b)) _
    (fun a x b => point (vote_field S c n k pad y a) i u x b)

end
end OwfCommit.V19EmitProofAnswer
