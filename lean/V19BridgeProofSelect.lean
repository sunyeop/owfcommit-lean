import V19BridgeProofInstall

/-! Compile disjoint tagged inputs to one finite table for gates and one for measurements. -/
namespace OwfCommit.V19BridgeProofSelect

open ClassicalInteraction
open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine Result)
open V19HonestProofBits (len)
open V19RoutineProofSum (numEq)
open V19NPRowCodec (encodeNat encodeTranscript)
open V19RoundProofBinary (encoded number_of_repr)
open V19RoutineProofScan (wrap project scan)
open GraphWire (frame encodeVector)
open V19BridgeProofFields V19BridgeProofQuery
open V19SharedOpeningProgram (Hardware guarded)
open V19SharedOpening (observe decodeReport)
open V19RoutineProofTotal (output)
open V19UniformSender (memory width Query)
open V19BridgeProofDispatch (Tag eitherFits)
open V19RoutineProofPredicate (branch Checks)
open V19RoutineProofEqual (words)
open V19BridgeProofInstall (guard_observe eval_output)
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

structure Job where
  X : Type
  n : X → ℕ
  bytes : X → Word
  answer : X → Word
  room : Fits n bytes
  work : Computes n bytes answer

namespace Job

variable (A B : Job)

def mark (tag : Tag) : Job where
  X := A.X
  n := A.n
  bytes x := tag.bits ++ A.bytes x
  answer := A.answer
  room := by
    apply ((const A.n tag.bits.length).add A.room).mono
    intro x
    simp [List.length_append]
  work := by
    have input : Fits A.n (fun x => tag.bits ++ A.bytes x) := by
      apply ((const A.n tag.bits.length).add A.room).mono
      intro x
      simp [List.length_append]
    have strip : Computes A.n (fun x => tag.bits ++ A.bytes x) A.bytes :=
      (drop input (identity _ _) (number input tag.bits.length)).output (by simp)
    exact strip.seq A.work

def Excludes (tag : Tag) := ∀ y, (B.bytes y).take tag.bits.length ≠ tag.bits

def cons (tag : Tag) (separate : B.Excludes tag) : Job where
  X := A.X ⊕ B.X
  n := Sum.elim A.n B.n
  bytes := Sum.elim (A.mark tag).bytes B.bytes
  answer := Sum.elim A.answer B.answer
  room := eitherFits (A.mark tag).room B.room
  work := by
    let R := Sum.elim A.n B.n
    let W := Sum.elim (A.mark tag).bytes B.bytes
    let T := Sum.elim A.answer B.answer
    have input : Fits R W := eitherFits (A.mark tag).room B.room
    let P := fun i => (W i).take tag.bits.length = tag.bits
    have test : Checks R W P :=
      words input (take input (identity R W) (number input tag.bits.length)) (literal input tag.bits)
    apply branch input test
    · have h : ∀ i : Subtype P, ∃ x, Sum.inl x = i.val := by
        rintro ⟨(x|y),hi⟩
        · exact ⟨x,rfl⟩
        · exact False.elim (separate y hi)
      choose k eq using h
      have same : (fun i : Subtype P => i.val) = fun i => Sum.inl (k i) := funext fun i => (eq i).symm
      unfold On
      change Computes (R ∘ (@Subtype.val _ P)) (W ∘ Subtype.val) (T ∘ Subtype.val)
      simp only [show (@Subtype.val _ P) = _ from same,Function.comp_def]
      exact (A.mark tag).work.restrict k
    · have h : ∀ i : {i // ¬ P i}, ∃ y, Sum.inr y = i.val := by
        rintro ⟨(x|y),hi⟩
        · exact False.elim (hi (by simp [P,W,mark]))
        · exact ⟨y,rfl⟩
      choose k eq using h
      have same : (fun i : {i // ¬ P i} => i.val) = fun i => Sum.inr (k i) := funext fun i => (eq i).symm
      unfold On
      change Computes (R ∘ (@Subtype.val _ (fun i => ¬ P i))) (W ∘ Subtype.val) (T ∘ Subtype.val)
      simp only [show (@Subtype.val _ (fun i => ¬ P i)) = _ from same,Function.comp_def]
      exact B.work.restrict k

def Emits (tag : Tag) (M : Machine) := ∀ x, Outputs M (A.n x) (tag.bits ++ A.bytes x) (A.answer x)

theorem gates (S F P R : Job) :
    ∃ M, S.Emits .source M ∧ F.Emits .first M ∧ P.Emits .prepare M ∧ R.Emits .read M := by
  let PR := P.cons (R.mark .read) .prepare (by intro x; simp [mark,Tag.bits])
  let FPR := F.cons PR .first (by rintro (x|x) <;> simp [PR,cons,mark,Tag.bits])
  let all := S.cons FPR .source (by rintro (x|x|x) <;> simp [FPR,PR,cons,mark,Tag.bits])
  obtain ⟨M,h⟩ := V19RoutineProofRelease.machine all.work (fits_of_computes all.work all.room)
  exact ⟨M,fun x => h (.inl x),fun x => h (.inr (.inl x)),fun x => h (.inr (.inr (.inl x))),
    fun x => h (.inr (.inr (.inr x)))⟩

theorem observer (F R L : Job) :
    ∃ M, F.Emits .first M ∧ R.Emits .read M ∧ L.Emits .label M := by
  let RL := R.cons (L.mark .label) .read (by intro x; simp [mark,Tag.bits])
  let all := F.cons RL .first (by rintro (x|x) <;> simp [RL,cons,mark,Tag.bits])
  obtain ⟨M,h⟩ := V19RoutineProofRelease.machine all.work (fits_of_computes all.work all.room)
  exact ⟨M,fun x => h (.inl x),fun x => h (.inr (.inl x)),fun x => h (.inr (.inr x))⟩

end Job
end OwfCommit.V19BridgeProofSelect
