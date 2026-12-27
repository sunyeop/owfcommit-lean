import OwfCommit.Circuits.Participants.PrefixRead

/-!
# Dispatch the bit-sender query header without touching its payload

Tags 00, 10, 11 and 011 are complete by themselves. The fifth tag, 010,
is followed by a unary width and exactly that many binary address bits.
Stack 3 accumulates the reversed header for later restoration. The control
does not decode an address to a unary value.
-/
namespace OwfCommit.CircuitBitPrefix

open StackProgramCode StackProgramBranches StackProgramUnary StackProgramCopy
open WordAlgorithmPair WordAlgorithmCalc WordAlgorithmMove
open CircuitPrefix
local infixr:62 " ▷ₛ " => StackProgramCode.seq
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- The counter is the width of the round field. -/
def saveIndex : Proc := unaryLoop 1 saveBit

private theorem save_one (b : Bool) (w v t : Word) :
    Runs saveBit (row (b::w) v [] t) (row w v [] (b::t)) [] 2 := by
  apply branch_pop (σ := row (b::w) v [] t) (s := 0) (a := w) (b := b) rfl
  change Runs (put 3 b) (wr (row (b::w) v [] t) 0 w) _ [] 1
  rw [set_src]
  have push := put_run (row w v [] t) 3 b
  change Runs _ _ (wr (row w v [] t) 3 (b::t)) _ _ at push
  rwa [set_tag] at push

theorem saveIndex_run (u w t : Word) :
    Runs saveIndex (row (u ++ w) (ones u.length) [] t)
      (row w [] [] (u.reverse ++ t)) [] (3*u.length+1) := by
  induction u generalizing t with
  | nil => exact repeat_empty rfl
  | cons b u ih =>
    have save := save_one b (u ++ w) (ones u.length) t
    have head : row (b::(u ++ w)) (ones (u.length+1)) [] t 1 = true::ones u.length :=
      cons_ones _
    rw [← set_size _ (ones (u.length+1)) [] t (ones u.length)] at save
    have go := unary_more head save (ih (b::t))
    rw [List.length_cons,List.reverse_cons,List.append_assoc]
    exact go.weaken (by omega)

/-- Preserve the full address code, including the leading width and
delimiter, even for the empty binary address of round zero. -/
def address : Proc := move 0 1 ▷ₛ copy 1 4 3 ▷ₛ put 3 false ▷ₛ saveIndex

theorem address_run (u w t : Word) :
    Runs address (row (pack u.length (u ++ w)) [] [] t)
      (row w [] [] ((pack u.length u).reverse ++ t)) [] (10*u.length+5) := by
  have a := split_run (σ := row (pack u.length (u ++ w)) [] [] t)
    (s := 0) (k := 1) (n := u.length) (t := u ++ w) (by decide) rfl rfl
  rw [set_src,set_size] at a
  have b := copy_run (σ := row (u ++ w) (ones u.length) [] t)
    (s := 1) (a := 4) (b := 3) (n := u.length) (by decide) (by decide) (by decide) rfl rfl
  rw [tag,set_tag] at b
  have c := put_run (row (u ++ w) (ones u.length) [] (ones u.length ++ t)) 3 false
  change Runs _ _ (wr (row (u ++ w) (ones u.length) [] (ones u.length ++ t)) 3
    (false::(ones u.length ++ t))) _ _ at c
  rw [set_tag] at c
  have d := saveIndex_run u w (false::(ones u.length ++ t))
  have rev : (pack u.length u).reverse ++ t = u.reverse ++ (false::(ones u.length ++ t)) := by
    simp [pack,ones,List.append_assoc]
  rw [rev]
  exact (a.thenDo (b.thenDo (c.thenDo d))).weaken (by omega)

def readTag (f : Bool → Proc) : Proc := branch 0 fun
  | none => idle ℕ
  | some b => put 3 b ▷ₛ f b

private theorem readTag_run {f : Bool → Proc} {b : Bool} {w t : Word} {τ : Mem} {k : ℕ}
    (run : Runs (f b) (row w [] [] (b::t)) τ [] k) :
    Runs (readTag f) (row (b::w) [] [] t) τ [] (k+2) := by
  apply branch_pop (σ := row (b::w) [] [] t) (s := 0) (a := w) (b := b) rfl
  change Runs (put 3 b ▷ₛ f b) (wr (row (b::w) [] [] t) 0 w) _ [] (k+1)
  rw [set_src]
  have push := put_run (row w [] [] t) 3 b
  change Runs _ _ (wr (row w [] [] t) 3 (b::t)) _ _ at push
  rw [set_tag] at push
  exact (push.thenDo run).weaken (by omega)

def parse : Proc :=
  readTag fun a => readTag fun b =>
    if !a && b then readTag fun c => if c then idle ℕ else address
    else idle ℕ

theorem short_run (a b : Bool) (h : (!a && b) = false) (w : Word) :
    Runs parse (row (a::b::w) [] [] []) (row w [] [] [b,a]) [] 5 := by
  apply readTag_run
  apply readTag_run
  simp only [h,Bool.false_eq_true,ite_false]
  exact idle_run _

theorem prepare_run (w : Word) :
    Runs parse (row (false::true::true::w) [] [] []) (row w [] [] [true,true,false]) [] 7 := by
  apply readTag_run
  apply readTag_run
  apply readTag_run
  exact idle_run _

theorem send_run (u w : Word) :
    Runs parse (row (false::true::false::(pack u.length u ++ w)) [] [] [])
      (row w [] [] ((false::true::false::pack u.length u).reverse)) [] (10*u.length+11) := by
  apply readTag_run
  apply readTag_run
  apply readTag_run
  have e : pack u.length u ++ w = pack u.length (u ++ w) := by
    simp [pack,List.append_assoc]
  rw [e]
  simpa only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append,
    Bool.false_eq_true,ite_false]
    using address_run u w [false,true,false]

/-- `B` limits only the number of binary digits, with no requirement on the
value of the encoded index. -/
inductive Header (B : ℕ) : Word → Prop
  | short (a b : Bool) (ok : (!a && b) = false) : Header B [a,b]
  | prepare : Header B [false,true,true]
  | send (u : Word) (fit : u.length ≤ B) : Header B (false::true::false::pack u.length u)

theorem Header.bounds {B : ℕ} {h : Word} (head : Header B h) (w : Word) :
    h.length ≤ 2*B+4 ∧
      Runs parse (row (h ++ w) [] [] []) (row w [] [] h.reverse) [] (10*B+11) := by
  cases head with
  | short a b ok => exact ⟨by simp,(short_run a b ok w).weaken (by omega)⟩
  | prepare => exact ⟨by simp,(prepare_run w).weaken (by omega)⟩
  | send u fit =>
    exact ⟨by simp; omega,(send_run u w).weaken (by omega)⟩

end OwfCommit.CircuitBitPrefix
