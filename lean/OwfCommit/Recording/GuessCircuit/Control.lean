import OwfCommit.Recording.GuessCircuit.Compile
import OwfCommit.Recording.ResponseSampler.Data

/-! Compile adaptive plan controllers that issue commands before the cutoff and a decision at the cutoff. -/
namespace OwfCommit.GuessCircuitControl

open ClassicalInteraction Matrix
open MeasuredProgramPlan (Plan eval Bounded)
open GuessCircuitPaths (yes effect)
open GuessCircuitCompile (Family Uniform Device Emits)
open ResponseSamplerData (Access Slots Serves)
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmPredicate (natLt natEq branch)
open VerifierInputLoad (gatesOf)
open VerifierInputList (Commands)
open WordAlgorithmSequence (serial)
open GateStream (encodeStep)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 2400
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {d k c : ℕ}

def limited (P : Plan Bool d k) (t : ℕ) : Plan Bool d k where
  word h := if h.length < t then P.word h else none
  output h := if h.length = t then P.output h else false

theorem closed (P : Plan Bool d k) (t : ℕ) (h : Bounded P t) : Bounded (limited P t) t := by
  intro g lt W eq
  exact h g lt W (by simpa only [limited,ite_eq_left lt] using eq)

theorem valid (P : Plan Bool d k) (t i : ℕ) (h : List (Bits k)) (len : h.length+i = t) :
    eval (limited P t) i h yes = eval P i h yes := by
  induction i generalizing h with
  | zero => simp [eval,limited,show h.length = t by omega]
  | succ i ih =>
    have step (a : Bits k) := ih (h ++ [a]) (by simp; omega)
    have same : (limited P t).word h = P.word h := by simp [limited,show h.length < t by omega]
    rw [eval,eval,same]
    cases P.word h <;> simp only [step]

variable {X : Type} {r p n w t : X → ℕ} {u : X → Word}

structure Code (r : X → ℕ) (u : X → Word) (t : X → ℕ) (P : Family p w n) : Prop where
  input : Fits r u
  scale : Computes r u (digits r)
  memory : Computes r u (digits p)
  width : Computes r u (digits w)
  count : Computes r u (digits t)
  random : Computes r u (digits n)
  bounds : ∀ x b, Bounded (P x b) (t x)
  serves : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (a : Y → X) (b : ∀ y, Bits (n (a y))),
    Access r u s v a → Computes s v (fun y => List.ofFn (b y)) →
    Serves s v (fun y => P (a y) (b y)) (fun y => t (a y)) (fun _ b => [b])

variable {P : Family p w n} (S : Code r u t P)

include S in
theorem uniform : Uniform r u t (fun x b => limited (P x b) (t x)) := by
  refine ⟨S.input,S.scale,S.memory,S.width,S.count,S.random,fun x b => closed _ _ (S.bounds x b),?_⟩
  intro Y s v a b h H R U B V N _
  let A : Access r u s v a := ⟨H,size H R,U⟩
  have L : Slots s v h := ⟨V,N⟩
  have J := S.serves a b A B
  have T := A.get S.count
  constructor
  · apply branch H (natLt H N T)
    · let g := fun y : {y // (h y).length < t (a y)} => y.val
      apply (J.command g (fun y => h (g y)) (Access.same H |>.restrict g) (L.restrict g)
        (fun y => y.property)).output
      intro y
      simp only [limited,g,ite_eq_left y.property]
    · let g := fun y : {y // ¬ (h y).length < t (a y)} => y.val
      apply (literal (H.restrict g) (serial encodeStep [])).output
      intro y
      simp only [limited,ite_eq_right y.property]
      rfl
  · apply branch H (natEq H N T)
    · let g := fun y : {y // (h y).length = t (a y)} => y.val
      apply (J.output g (fun y => h (g y)) (Access.same H |>.restrict g) (L.restrict g)
        (fun y => y.property)).output
      intro y
      simp only [limited,g,ite_eq_left y.property]
    · let g := fun y : {y // ¬ (h y).length = t (a y)} => y.val
      apply (literal (H.restrict g) [false]).output
      intro y
      simp only [limited,ite_eq_right y.property]

include S in
theorem build :
    ∃ D : ∀ x, Device (2^p x), Emits r u D ∧
      ∀ x, (D x).dilation.initᴴ * (D x).dilation.accept * (D x).dilation.init = effect (P x) (t x) := by
  obtain ⟨D,issued,e⟩ := GuessCircuitCompile.build (uniform S)
  refine ⟨D,issued,fun x => (e x).trans ?_⟩
  unfold effect
  apply congrArg (fun B : Operator (2^p x) => ((2:ℝ)^n x)⁻¹ • B)
  exact Finset.sum_congr rfl fun b _ => valid (P x b) (t x) (t x) [] (Nat.zero_add _)

end
end OwfCommit.GuessCircuitControl
