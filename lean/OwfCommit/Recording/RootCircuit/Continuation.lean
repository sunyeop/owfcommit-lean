import OwfCommit.Recording.RootCircuit.Post
import OwfCommit.Recording.ResponseSampler.Option
import OwfCommit.Recording.ResponseSampler.Compose

/-! A single post-mask execution combines one measured sender exchange,
the rest of the transcript and an instrument at the selected final row. -/
namespace OwfCommit.RootCircuitContinuation

open ClassicalInteraction NativeSenderOpening
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub
open MeasuredProgramPlan (Plan)
open ResponseSamplerData (Serves Access)
open ResponseSamplerCompose (thenDo)
open TrialSubspace (Run)
open RootCircuitPost (after)
open RootCircuitSuffix (terminal suffix)
open GuessCircuitPrefix (Place step span)
open SenderMachine (memory width)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r k n l j off len : X → ℕ} {u : X → Word}
  {β : X → Type} {enc : ∀ x, β x → Word}
  {P : BitProtocol} {A : SenderMachine.Program}
  {tape : ∀ x, Bits (P.receiverCoins (n x))}
  {live : X → Transcript → Bool} {a : X → Place}
  {bound : ∀ x, A.gates.fuel (n x) ≤ k x}
  {abort : ∀ x, β x}
  {last : ∀ x, Transcript → Message → Run (β x) (memory A (n x)) (k x) (l x)}

theorem after_serves {code : Place → Word}
    (bound : ∀ x, A.gates.fuel (n x) ≤ k x)
    (abort : ∀ x, β x)
    (last : ∀ x, Transcript → Message → Run (β x) (memory A (n x)) (k x) (l x))
    (input : Fits r u) (K : Computes r u (digits k)) (L : Computes r u (digits len))
    (first : Serves r u (fun x => step P A (n x) (k x) (live x) (tape x) (j x) (a x))
      (fun _ => 1) (fun _ => code))
    (rest : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (f : Y → X) (b : Y → Place),
      Access r u s v f → Computes s v (fun y => code (b y)) →
        Serves s v (fun y => span P A (n (f y)) (k (f y)) (live (f y)) (tape (f y))
          (off (f y)) (b y) (len (f y))) (fun y => len (f y)) (fun _ => code))
    (finish : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (f : Y → X) (b : Y → Place),
      Access r u s v f → Computes s v (fun y => code (b y)) →
        Serves s v (fun y => (terminal A (n (f y)) (k (f y)) (abort (f y))
          (last (f y)) (b y)).plan) (fun y => l (f y)) (fun y => enc (f y))) :
    Serves r u (fun x => (after P A (n x) (k x) (live x) (tape x) (abort x)
      (last x) (j x) (off x) (len x) (a x) (bound x)).plan)
      (fun x => 1+(len x+l x)) enc := by
  refine thenDo (m := fun x => len x+l x) (b := enc)
    (fun x b => (suffix P A (n x) (k x) (live x) (tape x) (abort x) (last x)
      (off x) (len x) b (bound x)).plan) first K (number input 1) ?_
  intro Y s v f h H _ _ D
  let b y := (step P A (n (f y)) (k (f y)) (live (f y)) (tape (f y))
    (j (f y)) (a (f y))).output (h y)
  refine thenDo (m := fun y => l (f y)) (b := fun y => enc (f y))
    (fun y z => (terminal A (n (f y)) (k (f y)) (abort (f y)) (last (f y)) z).plan)
    (rest f b H D) (H.get K) (H.get L) ?_
  intro Z q w g m G _ _ E
  exact finish _ _ (H.trans G) E

open ResponseSamplerOption (encode)

theorem terminal_serves {code : Transcript × Message → Word}
    (input : Fits r u) (stop : Computes r u (fun x => enc x (abort x)))
    (pos : Computes r u (fun x => encode code (a x)))
    (yes : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (f : Y → X) (z : Y → Transcript × Message),
      Access r u s v f → Computes s v (fun y => code (z y)) →
        Serves s v (fun y => (last (f y) (z y).1 (z y).2).plan)
          (fun y => l (f y)) (fun y => enc (f y))) :
    Serves r u (fun x => (terminal A (n x) (k x) (abort x) (last x) (a x)).plan) l enc := by
  apply ResponseSamplerOption.serves (o := a) (e := fun _ => code) input pos
  · intro Y s v f z H eq D
    simp only [eq,terminal]
    exact yes f z H D
  · intro Y s v f H eq
    simp only [eq,terminal]
    exact ResponseSamplerCompose.fixed (H.get stop)

end
end OwfCommit.RootCircuitContinuation
