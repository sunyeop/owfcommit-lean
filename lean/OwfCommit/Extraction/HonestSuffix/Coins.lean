import OwfCommit.Recording.RepairOperations.Uniform
import OwfCommit.Recording.ResponseSampler.Link
import OwfCommit.Recording.ResponseSampler.Data

/-! A single fresh Hadamard block samples an entire row inside the
adaptive plan and acts as the identity on the live memory. -/
namespace OwfCommit.HonestSuffixCoins

open ClassicalInteraction
open MeasuredProgramPlan (Plan Bounded eval)
open RepairOperation (coins coins_draw coins_bounded ipull_sample)
open HeavyParentInstrument (Program)
open EffectBound (pull)
open ResponseSamplerData (Serves)
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

def draw (p k c : ℕ) : Plan (Bits c) (2^p) k :=
  coins p k (Equiv.refl (Bits c))

theorem bounded (p k c : ℕ) (size : c ≤ k) : Bounded (draw p k c) 1 :=
  coins_bounded _ size

theorem law (p k c : ℕ) (size : c ≤ k) (E : Bits c → Operator (2^p)) :
    eval (draw p k c) 1 [] E = ∑ b, ((PMF.uniformOfFintype (Bits c)) b).toReal • E b := by
  have h := coins_draw (Function.Embedding.refl (Fin (2^p))) (Equiv.refl (Bits c)) size E
  rw [ipull_sample] at h
  exact h

theorem native {d : ℕ} (c : ℕ) (E : Bits c → Operator d) :
    pull (Program.draw (PMF.uniformOfFintype (Bits c)) d) E =
      ∑ b, ((PMF.uniformOfFintype (Bits c)) b).toReal • E b :=
  ipull_sample _ E

variable {X : Type} {r p k c : X → ℕ} {u : X → Word}

theorem serves (_input : Fits r u) (P : Computes r u (digits p))
    (K : Computes r u (digits k)) (C : Computes r u (digits c)) :
    Serves r u (fun x => draw (p x) (k x) (c x)) (fun _ => 1)
      (fun _ b => List.ofFn b) where
  command a h D H _ :=
    (RepairOperation.uniform_draw (p := fun i => p (a i)) (c := fun i => c (a i))
      (h := h) (fun _ => Equiv.refl _) D.fit (D.get P) (D.get C)
      ⟨D.get K,H.count,H.data⟩).1
  output a h D H _ :=
    (RepairOperation.uniform_draw (p := fun i => p (a i)) (c := fun i => c (a i))
      (h := h) (fun _ => Equiv.refl _) D.fit (D.get P) (D.get C)
      ⟨D.get K,H.count,H.data⟩).2

end
end OwfCommit.HonestSuffixCoins
