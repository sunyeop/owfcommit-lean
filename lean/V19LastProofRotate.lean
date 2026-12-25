import V19LastProofPack
import V19WireProofLayoutMap
import V19DrawProofInitShape
import V19CoherentProofStage

/-! A fixed wire permutation moves the two leading controller ancillas
to the end. The input now uses the same private prefix as the external
terminal operation. -/
namespace OwfCommit.V19LastProofRotate

open ClassicalInteraction Matrix SimulatorCost V19FiniteGateSet
open V19LastProofArm (Coord desc desc_length desc_inj)
open V19LastProofPack (blank desc_blank)
open V19DecodeProofWalk (Steps)
open V19WireProof (rename)
open V19WireProofInsert (run_insert)
open V19CoherentProofShape (Setup bits of_bits place workspace physical zeroes zeroes_add)
open V19CoherentProofStage (state)
open V19UniformWordMachine (Machine)
open ProverResponseLaw (insert)
open V19StackProofCode (Word)
open V19StackProofUnary (ones)
open V19RoutineProofCalc V19RoutineProofJoin V19RoutineProofSub
open V19RoutineProofSum (testLt)
open V19CircuitProofTable (room lift)
open V19DecodeProofList (Commands)
open V19GateStream (rawStep)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 870000
set_option maxRecDepth 2400

variable (q : ℕ)

def wire : Fin (q+2) ↪ Fin (q+2) where
  toFun j := ⟨if j.val < 2 then q+j.val else j.val-2,by split <;> omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have eq := congrArg Fin.val h
    dsimp only at eq
    split at eq <;> split at eq <;> omega

def move (v : Word) := v.drop 2 ++ v.take 2

def turn (x : Bits (q+2)) : Bits (q+2) := bits _ (move (List.ofFn x))

theorem size (x : Bits (q+2)) : (move (List.ofFn x)).length = q+2 := by simp [move]

theorem inside (x : Bits (q+2)) : turn q x ∘ wire q = x := by
  funext i
  have len : ((List.ofFn x).drop 2).length = q := by simp
  have H := V19CoherentProofScatter.bit (turn q x) (wire q i)
  rw [turn,of_bits (size q x)] at H
  apply Option.some.inj
  rw [Function.comp_apply,turn,← H,move]
  change (_ ++ _)[if i.val < 2 then q+i.val else i.val-2]? = some (x i)
  by_cases h : i.val < 2
  · rw [ite_eq_left h,List.getElem?_append_right (by omega),len,Nat.add_sub_cancel_left,
      List.getElem?_take_of_lt h]
    exact V19CoherentProofScatter.bit _ _
  · rw [ite_eq_right h,List.getElem?_append_left (by omega),List.getElem?_drop,
      Nat.add_sub_of_le (by omega : 2 ≤ i.val)]
    exact V19CoherentProofScatter.bit _ _

def index : Coord (q+2) ↪ Coord (q+2) := V19WireProofInsert.insert (wire q) (turn q) (inside q)

theorem moved (j : Coord (q+2)) : desc (index q j) = move (desc j) := by
  obtain ⟨x,rfl⟩ := (basis _).surjective j
  rw [index,V19WireProofInsert.insert_basis,desc,desc,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact of_bits (size q x)

theorem run_word (w : Steps (q+2)) :
    run (rename (wire q) w) * insert (index q) = insert (index q) * run w := by
  apply run_insert (wire q) (turn q) (inside q)
  intro _ _ i h
  exact False.elim (h (Finite.surjective_of_injective (wire q).injective i))

theorem address (j : Fin (q+2)) :
    (wire q j).val = if j.val < 2 then q+j.val else j.val-2 := rfl

theorem emit {X : Type} {r Q : X → ℕ} {u : X → Word} (w : ∀ x, Steps (Q x+2)) (input : Fits r u)
    (P : Computes r u (digits Q)) (W : Commands r u (fun x => (w x).map rawStep)) :
    Commands r u (fun x => (rename (wire (Q x)) (w x)).map rawStep) := by
  have K := plus input P (number input 2)
  apply V19WireProofCommands.commands (fun x => wire (Q x)) w input K K _ W
  let F := room input K
  let J := V19CircuitProofTable.index input K
  exact testLt F J (number F 2) (plus F (lift input K P) J) (minus F J (number F 2))

open V19CoherentProofShape (lead traceWord outputs desc_place desc_state zeroes_len)
open V19CoherentProofPad (zeros)
open private OwfCommit.V19NPLocalResponse.insert_comp from V19NPLocalResponse

variable (B : Setup) (M : Machine)

local notation "w" => B.p+workspace B M

def placed (x : Bits B.c) (h : List (Bits B.k)) : Coord B.p ↪ Coord (physical B M) :=
  (state B M rfl x h).trans (index w)

def row (x : Bits B.c) (h : List (Bits B.k)) :=
  traceWord B M false x h.length h (zeros (outputs B)) ++ [false,false]

theorem desc_placed (x : Bits B.c) (h : List (Bits B.k)) (le : h.length ≤ B.t)
    (j : Coord B.p) : desc (placed B M x h j) = desc j ++ row B M x h := by
  have base : desc (state B M rfl x h j) =
      false :: false :: (desc j ++ traceWord B M false x h.length h (zeros (outputs B))) :=
    desc_state B M rfl false x le le _ j
  rw [placed,Function.Embedding.trans_apply,moved,base]
  simp only [move,row,List.drop_succ_cons,List.drop_zero,List.take_succ_cons,List.take_zero,
    List.append_assoc]

theorem space : B.p ≤ physical B M := by unfold physical; omega

theorem blank_eq :
    (place B M rfl (zeroes (workspace B M))).trans (index w) = blank (space B M) := by
  apply V19LastProofPack.blank_of_eq
  intro j
  have base : desc (place B M rfl (zeroes (workspace B M)) j) =
      false :: false :: (desc j ++ zeroes (workspace B M)) :=
    desc_place B M rfl _ (zeroes_len _) j
  rw [Function.Embedding.trans_apply,moved,base,
    show physical B M - B.p = workspace B M + 2 by unfold physical; omega,zeroes_add (workspace B M) 2]
  simp only [move,List.drop_succ_cons,List.drop_zero,List.take_succ_cons,List.take_zero,List.append_assoc]
  rfl

def init : Steps (physical B M) := rename (wire w) (V19DrawProofInitShape.prepare B M)

theorem start_eq :
    run (init B M) * insert (blank (space B M)) =
      ∑ x : Bits B.c, (invSqrtTwo^B.c : ℂ) • insert (placed B M x []) := by
  rw [init,← blank_eq,← OwfCommit.V19NPLocalResponse.insert_comp,← Matrix.mul_assoc,run_word,
    Matrix.mul_assoc,V19DrawProofInitShape.start_eq,Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Matrix.mul_smul,OwfCommit.V19NPLocalResponse.insert_comp]
  rfl

def tick (j : Fin B.t) : Steps (physical B M) :=
  rename (wire w) (V19CoherentProofLayout.stage B M j)

theorem tick_eq (j : Fin B.t) :
    run (tick B M j) * insert (index w) =
      insert (index w) * run (V19CoherentProofLayout.stage B M j) := run_word _ _

end
end OwfCommit.V19LastProofRotate
