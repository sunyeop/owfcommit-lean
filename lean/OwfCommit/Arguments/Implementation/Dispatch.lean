import OwfCommit.Arguments.Implementation.Observe

/-! Join two families of computations at a public request tag. A zero round uses the first-call handler, all later rounds use the graph controller. -/
namespace OwfCommit.ArgumentImplementationDispatch

open ClassicalInteraction
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine Result)
open HonestImplementationBits (len)
open WordAlgorithmSum (numEq)
open NPRowCodec (encodeNat encodeTranscript)
open RoundInputCodeBinary (encoded number_of_repr)
open WordAlgorithmScan (wrap project scan)
open GraphWire (frame encodeVector)
open ArgumentImplementationFields ArgumentImplementationQuery
open OpeningLiveSend (graphQuery encode)
open SharedOpeningProgram (Hardware adaptive adaptivePhysical guarded)
open SharedOpening (report observe decodeReport reportFrame)
open WordAlgorithmTotal (output)
open VerifierInputReport (save)
open SenderMachine (memory width)
open GateArithmeticTable (room)
open WordAlgorithmPredicate (branch Checks iteWord)
open WordAlgorithmEqual (words)
open ArgumentImplementationObserve (request)
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

def mark : Word := [false,true,false,true]

inductive Tag where
  | source | first | prepare | read | label

def Tag.bits : Tag → Word
  | .source => [false,false]
  | .first => [false,true,false,false]
  | .prepare => [false,true,true]
  | .read => [true,false]
  | .label => [true,true]

def Outside (n : ℕ) (v : Word) : Prop :=
  ∃ (t : Tag) (w : Word), v = t.bits ++ (GateStream.unary n ++ w)

theorem Outside.extra {n : ℕ} {v : Word} (h : Outside n v) (w : Word) : Outside n (v ++ w) := by
  obtain ⟨t,a,rfl⟩ := h
  exact ⟨t,a ++ w,by simp only [List.append_assoc]⟩

theorem Outside.not_marked {n : ℕ} {v : Word} (h : Outside n v) : v.take 4 ≠ mark := by
  obtain ⟨t,a,rfl⟩ := h
  cases t <;> simp [Tag.bits,mark]

open private OwfCommit.NPRowCodec.unary from OwfCommit.Arguments.Provers.RowCodec

theorem marked (H : Hardware) (n j : ℕ) (t : Transcript) (f : Saved) (w : Word) :
    (request H n (j+1) t f ++ w).take 4 = mark := by
  have h : 0 < Nat.clog 2 (j+1+1) := by
    by_contra! bad
    have := Nat.le_pow_clog Nat.one_lt_two (j+1+1)
    rw [Nat.eq_zero_of_le_zero bad, pow_zero] at this
    omega
  simp only [request,query,SenderMachine.Query.encode,encodeNat,OwfCommit.NPRowCodec.unary]
  cases eq : Nat.clog 2 (j+1+1) with
  | zero => omega
  | succ k => rfl

variable {X Y : Type} {r : X → ℕ} {u v : X → Word} {s : Y → ℕ} {p q : Y → Word}

theorem eitherFits (A : Fits r u) (B : Fits s p) : Fits (Sum.elim r s) (Sum.elim u p) := by
  obtain ⟨a,b,h⟩ := A
  obtain ⟨c,d,k⟩ := B
  refine ⟨a+c,b+d,?_⟩
  rintro (x|y)
  · exact (h x).trans (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right
      (by omega : 0 < r x+1) (Nat.le_add_right _ _)))
  · exact (k y).trans (Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.pow_le_pow_right
      (by omega : 0 < s y+1) (Nat.le_add_left _ _)))

theorem merge (A : Fits r u) (B : Fits s p) (left : ∀ x, (u x).take 4 = mark)
    (right : ∀ y, (p y).take 4 ≠ mark) (C : Computes r u v) (D : Computes s p q) :
    ∃ M : Machine, (∀ x, Outputs M (r x) (u x) (v x)) ∧
      (∀ y, Outputs M (s y) (p y) (q y)) := by
  let R := Sum.elim r s
  let W := Sum.elim u p
  let T := Sum.elim v q
  have input : Fits R W := eitherFits A B
  let P := fun i => (W i).take 4 = mark
  have test : Checks R W P := words input (take input (identity R W) (number input 4)) (literal input mark)
  have covered : Computes R W T := by
    apply branch input test
    · have h : ∀ i : Subtype P, ∃ x, Sum.inl x = i.val := by
        rintro ⟨(x|y),hi⟩
        · exact ⟨x,rfl⟩
        · exact False.elim (right y hi)
      choose k eq using h
      have same : (fun i : Subtype P => i.val) = fun i => Sum.inl (k i) := funext fun i => (eq i).symm
      unfold On
      change Computes (R ∘ (@Subtype.val _ P)) (W ∘ Subtype.val) (T ∘ Subtype.val)
      simp only [show (@Subtype.val _ P) = _ from same,Function.comp_def]
      exact C.restrict k
    · have h : ∀ i : {i // ¬ P i}, ∃ y, Sum.inr y = i.val := by
        rintro ⟨(x|y),hi⟩
        · exact False.elim (hi (left x))
        · exact ⟨y,rfl⟩
      choose k eq using h
      have same : (fun i : {i // ¬ P i} => i.val) = fun i => Sum.inr (k i) := funext fun i => (eq i).symm
      unfold On
      change Computes (R ∘ (@Subtype.val _ (fun i => ¬ P i))) (W ∘ Subtype.val) (T ∘ Subtype.val)
      simp only [show (@Subtype.val _ (fun i => ¬ P i)) = _ from same,Function.comp_def]
      exact D.restrict k
  obtain ⟨M,ok⟩ := WordAlgorithmRelease.machine covered (fits_of_computes covered input)
  exact ⟨M,fun x => ok (.inl x),fun y => ok (.inr y)⟩

theorem parameterOutside (input : Fits r u) (outside : ∀ x, Outside (r x) (u x)) :
    Computes r u (digits r) := by
  choose a w h using outside
  have U := identity r u
  have A := words input (take input U (number input 2)) (literal input [false,true])
  have B := words input (take input U (number input 3)) (literal input [false,true,false])
  have W : Computes r u (fun x => GateStream.unary (r x) ++ w x) := by
    apply (iteWord input A (iteWord input B (drop input U (number input 4))
      (drop input U (number input 3))) (drop input U (number input 2))).output
    intro x
    rw [h]
    cases a x <;> simp [Tag.bits]
  exact (parameter input W).1

structure Extra (limit : ℕ → ℕ) where
  n : ℕ
  bytes : Word
  kind : Outside n bytes
  size : bytes.length ≤ limit n

theorem compile {limit : ℕ → ℕ} (bound : Poly id limit) (input : Fits r u)
    (left : ∀ x, (u x).take 4 = mark) (C : Computes r u v) (M : Machine)
    (guard : Bool) :
    ∃ L : Machine, (∀ x, Outputs L (r x) (u x) (v x)) ∧
      (∀ n w, Outside n w → w.length ≤ limit n → Outputs L n w
        (if guard then (observe (guarded M) n (true::w)).val else output (M.run n w))) := by
  let E := Extra limit
  have B : Fits (Extra.n (limit := limit)) Extra.bytes :=
    (bound.restrict Extra.n).mono (fun i : E => i.size)
  have N := parameterOutside B (fun i => i.kind)
  have W := identity (Extra.n (limit := limit)) Extra.bytes
  have D : Computes (Extra.n (limit := limit)) Extra.bytes (fun i =>
      if guard then (observe (guarded M) i.n (true::i.bytes)).val else output (M.run i.n i.bytes)) := by
    cases guard
    · exact (WordAlgorithmTotal.machine B M W N).2.1
    · exact VerifierInputReport.observed B (guarded M) (cat B (literal B [true]) W) N
  obtain ⟨L,ok,more⟩ := merge input B left (fun i => i.kind.not_marked) C D
  exact ⟨L,ok,fun n w ho hs => more ⟨n,w,ho,hs⟩⟩

end OwfCommit.ArgumentImplementationDispatch
