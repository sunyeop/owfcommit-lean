import OwfCommit.Recording.Construction.Connect
import OwfCommit.Recording.Construction.Tag
import OwfCommit.Hashing.TargetReduction.Pairing
import OwfCommit.Extraction.ChoiceCircuit.Codec
import OwfCommit.Extraction.HonestSuffix.Code

/-! Use the same encoding for the selected choice on either side of the row queries, and split the completed transcript from its sender state at the final step. -/
namespace OwfCommit.RecorderConstructionWire

open ClassicalInteraction PublicHashKey OperationalPooledCHV CHVPrefixExecution
open MeasuredProgramPlan (Plan)
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin
open ResponseSamplerData (Serves Access)
open ResponseSamplerOption (encode)
open RecorderConstructionSupport (Output)
open WordAlgorithmScan (project)
open WordAlgorithmRelease (literal)
open ChoiceCircuitCodec (save)
open RecorderConstructionPrefix (Start Completed RowPlan ask prefixPlan)
open RecorderConstructionTag (check Terminal tagged)
open RecorderConstructionConnect (saved attach carry)
open MeasuredProgramSpec (record)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option maxRecDepth 3000
set_option maxHeartbeats 1750000
attribute [local irreducible] ProtocolGrid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {T : Type} {r n a b D k s t : T → ℕ} {u : T → Word}
  {normal : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true} {sign : Bool}
  (X : ∀ x, Native I f (n x) (normal x) sign (a x) (b x))
  (code : ∀ x, Coord (X x) → Word)

def pair (x : T) :=
  saved (fun τ : Tape (n x) (d (n x)) => HonestSuffixTape.pack τ) (code x)

variable {U : ∀ x, Plan (Option (Start (X x))) (D x) (k x)}
    {P : ∀ x, RowPlan (X x) (D x) (k x)}

theorem rows (input : Fits r u) (K : Computes r u (digits k)) (S : Computes r u (digits s))
    (first : Serves r u U s (fun x => encode (saved save (code x))))
    (g : ∀ {Y : Type} {l : Y → ℕ} {v : Y → Word} (w : Y → T)
      (p : ∀ y, Pick (X (w y))) (q : ∀ y, Coord (X (w y))),
      Access r u l v w →
      (∀ y, Output (U (w y)) (s (w y)) (some (p y,q y))) →
      Computes l v (fun y => save (p y)) → Computes l v (fun y => code (w y) (q y)) →
      Serves l v (fun y => P (w y) (p y) (q y)) (fun y => t (w y))
        (fun y => encode (pair X code (w y)))) :
    Serves r u (fun x => prefixPlan (X x) (U x) (s x) (P x))
      (fun x => s x + t x) (fun x => encode (saved save (pair X code x))) := by
  apply attach (t := t) (empty := fun _ => none) (fun x => ask (X x) (P x)) first K S
    (fun _ => rfl) (literal input [false])
  intro Y l v w z H out Z
  obtain ⟨J,C⟩ := project H.fit Z
  exact carry (w := fun y => (z y).1) (b := fun _ => save)
    (g w (fun y => (z y).1) (fun y => (z y).2) H out J C) J

theorem finish {M : ∀ x, Plan (Option (Completed (X x))) (D x) (k x)}
    {E : ∀ x, Terminal (X x) (D x) (k x)}
    (input : Fits r u) (N : Computes r u (digits n)) (K : Computes r u (digits k))
    (S : Computes r u (digits s))
    (first : Serves r u M s (fun x => encode (saved save (pair X code x))))
    (g : ∀ {Y : Type} {l : Y → ℕ} {v : Y → Word} (w : Y → T)
      (p : ∀ y, Pick (X (w y))) (τ : ∀ y, Tape (n (w y)) (d (n (w y))))
      (q : ∀ y, Coord (X (w y))), Access r u l v w →
      (∀ y, Output (M (w y)) (s (w y)) (some (p y,τ y,q y))) →
      Computes l v (fun y => save (p y)) →
      Computes l v (fun y => HonestSuffixTape.pack (τ y)) →
      Computes l v (fun y => code (w y) (q y)) →
      Serves l v (fun y => E (w y) (p y,τ y,q y)) (fun y => t (w y)) (fun _ => record)) :
    Serves r u (fun x => tagged (X x) (M x) (s x) (E x))
      (fun x => s x + t x) (fun _ => record) := by
  apply attach (t := t) (empty := fun _ => none) (fun x => check (X x) (E x)) first K S
    (fun _ => rfl) (TargetReductionPairing.empty input N)
  intro Y l v w z H out Z
  obtain ⟨J,C⟩ := project H.fit Z
  obtain ⟨O,Q⟩ := project H.fit C
  exact g w (fun y => (z y).1) (fun y => (z y).2.1) (fun y => (z y).2.2) H out J O Q

end

end OwfCommit.RecorderConstructionWire
