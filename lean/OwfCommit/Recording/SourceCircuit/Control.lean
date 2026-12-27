import OwfCommit.Recording.SourceCircuit.Overwrite
import OwfCommit.Recording.SourceCircuit.Word
import OwfCommit.Recording.ResponseSampler.Option

/-! A measured label may be held by the classical controller across
the complete basis overwrite. -/
namespace OwfCommit.SourceCircuit
open SenderMachine (Program width memory)
open StackProgramCode WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin
open TrialSubspace (Run changeLabel seq_serves)
open ResponseSamplerData (Serves Access)
open ResponseSamplerCompose (transform)
open FiniteGateSet (basis)
open WordAlgorithmRelease (literal)
open MeasuredProgramSpec (record)
open WordAlgorithmBit (byBit uniformBits)
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r p k : X → ℕ} {u : X → Word} {Z : X → Type} {enc : ∀ x, Z x → Word}

theorem erased_serves (P : ∀ x, Run (Z x) (2^(p x)) (k x) 6)
    (z : ∀ x, Fin (2^(p x))) (fit : ∀ x, p x ≤ k x)
    (input : Fits r u) (W : Computes r u (digits p)) (K : Computes r u (digits k))
    (B : Computes r u (fun x => List.ofFn ((basis (p x)).symm (z x))))
    (S : Serves r u (fun x => (P x).plan) (fun _ => 6) enc) :
    Serves r u (fun x => (erased (P x) (z x) (fit x)).plan) (fun _ => 8) enc := by
  apply seq_serves (P := P) (m := fun _ => 2)
    (fun x y => changeLabel (overwrite (z x) (fit x)) (fun _ => y))
    S K (number input 6)
  intro Y s v a y G Y₀
  apply transform (fun i _ => y i)
    (overwrite_serves (z := fun i => z (a i)) (fun i => fit (a i))
      G.fit (G.get W) (G.get K) (G.get B))
  intro T t w b _ H _
  exact H.get Y₀

theorem missing (input : Fits r u) (W : Computes r u (digits p)) :
    Computes r u (fun x => @record (p x) none) := by
  apply (uniformBits input (plus input W (number input 1)) false).output
  intro x
  rw [List.replicate_succ]
  simp [record]

theorem attach_word {m : X → ℕ} {w : ∀ x, Option (Bits (m x))}
    {y : ∀ x, Option (Bits (p x))} (input : Fits r u) (M : Computes r u (digits m))
    (U : Computes r u (fun x => record (w x))) (Y : Computes r u (fun x => record (y x))) :
    Computes r u (fun x => record (wordOf (w x) (y x))) := by
  have ok : Computes r u (fun x => [(y x).isSome]) := by
    apply (WordAlgorithmSlice.take input Y (number input 1)).output
    intro x
    rfl
  apply (byBit input ok U (missing input M)).output
  intro x
  cases y x <;> rfl

end
end OwfCommit.SourceCircuit
