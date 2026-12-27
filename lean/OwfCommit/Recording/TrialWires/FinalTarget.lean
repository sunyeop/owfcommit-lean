import OwfCommit.Recording.TrialWires.FinalServe
import OwfCommit.Protocol.HonestImplementation.Lookup

/-! The branch selector is the public lookup on the completed
triangular transcript. The coarse record retains the private index
bits followed by the fingerprint encoding. -/
namespace OwfCommit.TrialWireFinalTarget

open InteractiveHashing NativeIHSource SourceStopExecution.Recorder
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmGrowth
open WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmHistory (History)
open WordAlgorithmSlice (take)
open ResponseSamplerOption (encode flag byCode)
open TrialWireFinalServe (Testable)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

theorem rows {m k : ℕ} (t : PublicTranscript m k) (p : ℕ) :
    (encodeFrom p t).length = m := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    change (Bits (k+m) × Bool) × PublicTranscript m k at t
    obtain ⟨⟨h,c⟩,t⟩ := t
    rw [encodeFrom,List.length_cons,ih]

theorem lookup_wire {i m k : ℕ} (index : Fin i ≃ Bits k) (t : PublicTranscript m k)
    (z : Fin i) :
    NativeTreeProtocol.lookup (encodeFrom 0 t) (List.ofFn (index z)) =
      List.ofFn (lookupIndex index t z) := by
  rw [NativeTreeProtocol.lookup,rows,List.length_ofFn,wireLookup_encode]
  rfl

def label {i g k : ℕ} (index : Fin i ≃ Bits k) (stamp : Fin g → Word) :
    Record i g → Word :=
  encode fun z => List.ofFn (index z.1) ++ stamp z.2

variable {X : Type} {r i g m k : X → ℕ} {u : X → Word}
  (index : ∀ x, Fin (i x) ≃ Bits (k x))
  (t : ∀ x, PublicTranscript (m x) (k x))
  (target : ∀ x, Bits (k x + m x))

theorem selected (fit : Fits r u) (T : History r u (fun x => encodeFrom 0 (t x)))
    (B : Computes r u (fun x => List.ofFn (target x))) (z : ∀ x, Fin (i x))
    (Z : Computes r u (fun x => List.ofFn (index x (z x)))) :
    Computes r u (fun x => [decide (lookupIndex (index x) (t x) (z x) = target x)]) := by
  have W := HonestImplementationLookup.lookup fit T Z
  have L : Computes r u (fun x => List.ofFn (lookupIndex (index x) (t x) (z x))) :=
    W.output fun x => lookup_wire _ _ _
  exact WordAlgorithmEqual.bits fit L B

theorem testable (stamp : ∀ x, Fin (g x) → Word)
    (K : Computes r u (digits k)) (T : History r u (fun x => encodeFrom 0 (t x)))
    (B : Computes r u (fun x => List.ofFn (target x))) :
    Testable r u (fun x => label (index x) (stamp x))
      (fun x j => decide (lookupIndex (index x) (t x) j = target x)) := by
  intro Y s v p z H R
  let e := fun y (o : Fin (i (p y)) × Fin (g (p y))) =>
    List.ofFn (index (p y) o.1) ++ stamp (p y) o.2
  have code : Computes s v (fun y => encode (e y) (z y)) := R
  refine ⟨flag (e := e) (o := z) H.fit code,?_⟩
  apply byCode (e := e) (o := z) H.fit code
  · intro Z a o eq val
    let G := H.restrict a
    have idx : Computes _ _ (fun x => List.ofFn (index (p (a x)) (o x).1)) :=
      (take G.fit val (G.get K)).output (by
        intro x
        simp only [e]
        exact List.take_left' (by simp))
    have result := selected (fun x => index (p (a x))) (fun x => t (p (a x)))
      (fun x => target (p (a x))) G.fit (G.get T) (G.get B) (fun x => (o x).1) idx
    apply result.output
    intro x
    rw [eq]
    rfl
  · intro Z a eq
    apply (literal (H.fit.restrict a) [false]).output
    intro x
    rw [eq]
    rfl

end
end OwfCommit.TrialWireFinalTarget
