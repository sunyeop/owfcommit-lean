import OwfCommit.Circuits.Printing.Compile
import OwfCommit.Circuits.Printing.Reverse

/-!
# No hidden environment in the length-uniform compilation

A packet using every wire of its declared width has just one nonzero
row in the remaining environment. The row contains the input word,
unchanged, surrounded by zeros. This is stronger than equality after
taking a partial trace.
-/
namespace OwfCommit.PrintedCircuit.Static

open ClassicalInteraction
open CHVStartupWirePadding (pairBasis padWord run_pad_entry)
open CanonicalCircuit (Packet)
open CircuitStandardControl (Operations)
open FrontierCircuit (operator)
open VerifierInputWalk (Steps)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000

variable {n p : ℕ} {q : ℕ → ℕ}

def Family.rest (F : Family) (x : Bits n) (p : ℕ) : Fin (2^F.extra n p) :=
  pairBasis (F.data n-p) _ (0,Family.seed x (F.work n))

variable {B : CircuitStandardControl.Block q} {W : Operations q} (h : B.Implements W)

include h in
theorem padded_K (x : Bits n) (le : p ≤ q n) (w : Steps p)
    (e : W n x = extend (q n) ⟨p,w⟩) (b : Fin (2^((board B).extra n p))) :
    (board B).K x le b = if b = (board B).rest x p then SimulatorCost.run w else 0 := by
  obtain ⟨⟨u,v⟩,rfl⟩ := (pairBasis (q n-p) (n+B.scratch n)).surjective b
  let a := Nat.add_sub_of_le le
  let f := congrArg (· + (n+B.scratch n)) a
  ext i j : 1
  simp only [Family.rest,Family.K,sector,board,(pairBasis _ _).injective.eq_iff,
    Prod.mk.injEq]
  rw [port_assoc _ f,port_assoc _ f,port_cast a,port_cast a]
  erw [column h x,e]
  dsimp only [extend]
  rw [dite_eq_left le,move_entry,run_pad_entry]
  split_ifs <;> first | rfl | tauto

structure Clean (W : Writer) (F : Family) : Prop extends Implements W F where
  row : ∀ (v : Message) (P : Packet), W.output v = P.code →
    ∀ (le : P.width ≤ F.data v.length) (b : Fin (2^F.extra v.length P.width)),
      F.K v.get le b = if b = F.rest v.get P.width then SimulatorCost.run P.word else 0

theorem clean (T : Writer) : ∃ F, Clean T F := by
  obtain ⟨c,k,h⟩ := T.bound
  obtain ⟨B,g,_⟩ := CircuitStandardControl.compile (generated T h)
  refine ⟨board B,⟨board_uniform B,h,?_⟩,?_⟩
  · intro v p U e r ρ
    have fit : U.packet.width ≤ c*(v.length+1)^k := by
      have b : (T.output v).length ≤ c*(v.length+1)^k := h v
      rw [e] at b
      have z := U.packet.size
      omega
    have eq : p ≤ c*(v.length+1)^k := (Nat.le_add_right p U.extra).trans fit
    rw [Family.apply,run_eq g v.get eq]
    simp only [online,List.ofFn_get,e,packet U fit eq]
  · intro v P e le b
    refine padded_K g _ le P.word ?_ b
    simp only [online,List.ofFn_get,e,fill_code]

end
end OwfCommit.PrintedCircuit.Static
