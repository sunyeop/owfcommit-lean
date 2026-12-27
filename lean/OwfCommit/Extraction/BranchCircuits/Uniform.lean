import OwfCommit.Extraction.BranchCircuits.Law
import OwfCommit.Extraction.BranchCircuits.Space
import OwfCommit.Extraction.BranchCircuits.Step

/-! A single classical generator for the recursive campaign, including
the zero-round selector. It returns the same option encoding expected
by the suffix controller. -/
namespace OwfCommit.BranchCircuitUniform

open ClassicalInteraction
open StackProgramCode (Word)
open MeasuredProgramPlan (Plan)
open ResponseSamplerLocal (constant bind)
open ResponseSamplerLoop (loop atTick update inside done)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open HonestSuffixCode (Point point cell payload)
open ResponseSamplerOption (encode byCode)
open RecorderConstructionNode (Row History tick next extend)
open RecorderConstructionBranch (Body run)
open WordAlgorithmCalc WordAlgorithmJoin
open WordAlgorithmGrowth (Poly const)
open WordAlgorithmSub (minus)
open WordAlgorithmMul (times)
open WordAlgorithmPredicate (natEq)
open WordAlgorithmSlice (take drop joinWords)
open WordAlgorithmScan (wrap project)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmRelease (literal)
open GateArithmeticPacket (cat)
open ResponseSamplerData (Access Slots Serves)
open ResponseSamplerCompose (transform)
open RowSynthesisCodec (output)

open BranchCircuitState
open BranchCircuitData (Rows)
open BranchCircuitCodec (seed finish_code)
open ResponseSamplerLoop (Iterate)

variable {X : Type} {r D k t m w pos : X → ℕ} {u : X → Word}
    {B : ∀ x, Body Point (D x) (k x)}
    {s : ∀ x, Fin (m x+1)} {y : ∀ x, Bits (w x + m x)} {q : X → Point}

theorem pull (A : Rows r u B t m w pos) {Y : Type} {l : Y → ℕ} {v : Y → Word} {a : Y → X}
    (G : Access r u l v a) :
    Rows l v (fun i => B (a i)) (fun i => t (a i)) (fun i => m (a i))
      (fun i => w (a i)) (fun i => pos (a i)) where
  code p j c z b y₀ H := A.code (fun i => a (p i)) j c z b y₀ (G.trans H)
  growth := by
    obtain ⟨cap,C,H⟩ := A.growth
    exact ⟨fun i => cap (a i),C.compose (a := a) G.scale,fun i => H (a i)⟩

theorem iterate (A : Rows r u B t m w pos)
    (input : Fits r u) (K : Computes r u (digits k)) (T : Computes r u (digits t))
    (M : Computes r u (digits m)) (W : Computes r u (digits w))
    (P : Computes r u (digits pos)) (S : Computes r u (digits fun x => (s x).val))
    (Y : Computes r u (fun x => List.ofFn (y x))) (Q : Computes r u (fun x => point (q x))) :
    Iterate r u (fun x => initial [] (y x) (q x)) m t
      (fun x => step (B x) (m x) (w x) (pos x) (s x).val) (fun _ => encode record) where
  count := M
  width := K
  period := T
  seed := seed input Y Q
  space := by
    obtain ⟨z,Z,b⟩ := BranchCircuitSpace.bound A input M W (fun x => (s x).val)
      (fun x => initial [] (y x) (q x)) (seed input Y Q)
    exact ⟨z,Z,fun x i h hi _ => b x i h hi⟩
  step a i o H hi I O := BranchCircuitStep.one A M W P S a i o H hi I O

theorem serves (A : Rows r u B t m w pos)
    (input : Fits r u) (K : Computes r u (digits k)) (T : Computes r u (digits t))
    (M : Computes r u (digits m)) (W : Computes r u (digits w))
    (P : Computes r u (digits pos)) (S : Computes r u (digits fun x => (s x).val))
    (Y : Computes r u (fun x => List.ofFn (y x))) (Q : Computes r u (fun x => point (q x))) :
    Serves r u (fun x => run (B x) (t x) (m x) (w x) (pos x) (s x) (y x) (q x))
      (fun x => m x * t x) (fun _ => encode payload) := by
  have L := ResponseSamplerLoop.serves
    (iterate (s := s) (y := y) (q := q) A input K T M W P S Y Q)
  constructor
  · intro Z l v a h H F lt
    apply (L.command a h H F lt).output
    intro i
    exact congrArg (fun v => WordAlgorithmSequence.serial GateStream.encodeStep
      (VerifierInputLoad.gatesOf v))
      (BranchCircuitLaw.command (B (a i)) _ _ _ (pos (a i)) (s (a i)) [] (y (a i)) (q (a i))
        (h i) (lt i))
  · intro Z l v a h H F eq
    apply (finish_code H.fit (L.output a h H F eq)).output
    intro i
    exact BranchCircuitLaw.output _ _ _ _ _ _ _ _ _ (eq i)

end
end OwfCommit.BranchCircuitUniform
