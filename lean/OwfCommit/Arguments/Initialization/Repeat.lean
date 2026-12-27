import OwfCommit.Arguments.Initialization.Tape

/-! Uniform composition of a bounded counted loop. The accumulated state
is needed to generate either the next request or its final reply. -/
namespace OwfCommit.ProverInitializationRepeat

open ClassicalInteraction HamiltonianProtocol MatrixGuess ArgumentReduction
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift source extended)
open WordAlgorithmSum (numEq)
open GateArithmeticPacket (cat)
open WordAlgorithmPredicate (Checks branch natEq natLt iteWord transfer)
open WordAlgorithmScan (wrap project prefixLen)
open WordAlgorithmTrace (record)
open WordAlgorithmSequence (Data serial)
open HonestImplementationCases (Bit byTest casesOf defaultCase)
open HonestImplementationBits (len)
open ProverInitializationScript (History Script readout)
open RoundSchedulePlan (bytes bytes_length)
open VerifierInputList (Commands)
open VerifierInputLoad (instructions gatesOf)
open FiniteGateSet (basis)
open SharedOpeningProgram (Hardware Query Program adaptivePhysical guarded sourcePhysical)
open SenderMachine (memory width)
open GraphWire (frame)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

open ProverInitializationTape (Tape)

variable {X : Type} {r d k m a : X → ℕ} {u : X → Word} {Y : X → Type}
    {f : ∀ x, ℕ → Y x → Script (d x) (k x) (Y x)} {e : ∀ x, Y x → Word}
    {z : ∀ x, Y x} {h : ∀ x, History (k x)}

structure Info (r : X → ℕ) (u : X → Word) {Y : X → Type} (e : ∀ x, Y x → Word)
    {d k : X → ℕ} (S : ∀ x, Script (d x) (k x) (Y x)) (h : ∀ x, History (k x)) : Prop where
  gates : Commands r u (fun x => gatesOf ((S x).word (h x)))
  value : Computes r u (fun x => e x ((S x).value (h x)))

abbrev state (m : X → ℕ) (f : ∀ x, ℕ → Y x → Script (d x) (k x) (Y x))
    (z : ∀ x, Y x) (h : ∀ x, History (k x)) (x : X) (i : ℕ) :=
  Script.replay (m x) (f x) (z x) (h x) i

structure Clocked (r : X → ℕ) (u : X → Word) (m a : X → ℕ)
    {Y : X → Type} (e : ∀ x, Y x → Word)
    {d k : X → ℕ} (f : ∀ x, ℕ → Y x → Script (d x) (k x) (Y x)) (z : ∀ x, Y x) : Prop where
  stride : Computes r u (digits m)
  count : Computes r u (digits a)
  start : Computes r u (fun x => e x (z x))
  bound : ∃ b : X → ℕ, Poly r b ∧ ∀ x (j : ℕ), j < a x → ∀ h : History (k x),
    (e x (Script.replay (m x) (f x) (z x) h j)).length ≤ b x
  visit : ∀ {Z : Type} (p : Z → X) {v : Z → Word} {j : Z → ℕ}
      {y : ∀ i, Y (p i)} {h : ∀ i, History (k (p i))},
    Fits (fun i => r (p i)) v →
    Computes (fun i => r (p i)) v (fun i => u (p i)) →
    Computes (fun i => r (p i)) v (digits j) →
    (∀ i, j i < a (p i)) →
    Computes (fun i => r (p i)) v (fun i => e (p i) (y i)) →
    Tape (fun i => r (p i)) v h →
    Info (fun i => r (p i)) v (fun i => e (p i)) (fun i => f (p i) (j i) (y i)) h

namespace Clocked

theorem restrict (A : Clocked r u m a e f z) {Z : Type} (p : Z → X) :
    Clocked (fun i => r (p i)) (fun i => u (p i)) (fun i => m (p i)) (fun i => a (p i))
      (fun i => e (p i)) (fun i => f (p i)) (fun i => z (p i)) := by
  refine ⟨A.stride.restrict p,A.count.restrict p,A.start.restrict p,?_,?_⟩
  · obtain ⟨b,B,le⟩ := A.bound
    exact ⟨fun i => b (p i),B.restrict p,fun i => le (p i)⟩
  · intro T q v j y t
    exact A.visit (p ∘ q) (v := v) (j := j) (y := y) (h := t)

theorem accumulator (A : Clocked r u m a e f z) (input : Fits r u)
    (H : Tape r u h) {n : X → ℕ} (N : Computes r u (digits n)) (le : ∀ x, n x ≤ a x) :
    Computes r u (fun x => e x (state m f z h x (n x))) := by
  let s := fun x i => e x (state m f z h x i)
  apply WordAlgorithmFold.fold (f := s) input N A.start
  · obtain ⟨b,B,ok⟩ := A.bound
    exact (B.restrict (fun i : Range n => i.1)).mono fun i =>
      ok i.1 i.2.val (i.2.isLt.trans_le (le i.1)) (h i.1)
  · intro V U J S
    let p := fun i : Range n => i.1
    have old := (H.restrict p).rebase U
    have part := old.part V (U.seq (A.stride.restrict p)) J
    exact (A.visit p (j := fun i => i.2.val) (y := fun i => state m f z h i.1 i.2.val)
      V U J (fun i => i.2.isLt.trans_le (le i.1)) S part).value

theorem read (A : Clocked r u m a e f z) (input : Fits r u) (H : Tape r u h) :
    Info r u e (fun x => Script.loop (m x) (f x) (z x) (a x)) h := by
  refine ⟨?_,A.accumulator input H A.count (fun _ => le_rfl)⟩
  let j := fun x => (h x).length / m x
  have J := WordAlgorithmSum.floor input H.length A.stride
  apply branch input (natLt input H.length (times input A.count A.stride))
  · let p := Subtype.val (p := fun x => (h x).length < a x * m x)
    have lt (i) : j (p i) < a (p i) := by
      have pos : 0 < m (p i) := by
        by_contra! le
        have eq := Nat.eq_zero_of_le_zero le
        have bad : (h (p i)).length < a (p i) * m (p i) := i.property
        simp [eq] at bad
      exact (Nat.div_lt_iff_lt_mul pos).mpr i.property
    have U := input.restrict p
    have T := H.restrict p
    have S := (A.restrict p).accumulator U T (J.restrict p) (fun i => (lt i).le)
    have steps := A.visit p (j := fun i => j (p i))
      (y := fun i => state m f z h (p i) (j (p i))) U (identity _ _) (J.restrict p) lt S
      (T.rest U (times U (J.restrict p) (A.stride.restrict p)))
    apply steps.gates.output
    intro i
    simp only [Script.loop,ite_eq_left i.property]
    rfl
  · apply (literal (input.restrict (Subtype.val (p := fun x => ¬(h x).length < a x * m x))) [false]).output
    intro i
    simp only [Script.loop,ite_eq_right i.property]
    rfl

end Clocked
end
end OwfCommit.ProverInitializationRepeat
