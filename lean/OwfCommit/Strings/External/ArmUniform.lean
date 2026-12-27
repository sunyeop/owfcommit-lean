import OwfCommit.Strings.External.ArmUniformBase
import OwfCommit.Arguments.Implementation.Grow

/-!
# Uniform generation of the measured arm at an external length

The generator receives the requested length and the chosen position
alongside the row. The preparation and the two controlled circuits
depend on the row. The marker uses a conjunction over the requested
positions, a test of the current bit, and the preceding output bits.
The final test reads the stored marker and the control wire.
-/
namespace OwfCommit.LengthArm

open StringCommitment (Sender Row Uniform Public Request)
open LengthBridge (Response resize)
open LengthReflect (Implementation)
open LengthTail (Length)
open StackProgramCode (Word)
open WordAlgorithmCalc (Computes)
open WordAlgorithmJoin (digits number plus)
open HonestImplementationBits (both neg)
open GateArithmeticPacket (cat)
open TerminalCircuitRail (forget)
open CHVStartupWirePadding (padWord)
open VerifierInputList (Commands)
open GateStream (rawStep)
open ArgumentImplementationRail (rail coordinates)
open ArgumentImplementationMarker (mark accept)
open private OwfCommit.StringCommitment.subrequest OwfCommit.StringCommitment.earlier_code from OwfCommit.Strings.Mark

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

theorem generated (P : BitProtocol) {m : ℕ → ℕ} (A : Sender m) (R : Response A)
    (W : Implementation A) (U : ℕ → ℕ)
    (ok : Public P) (a : Uniform A) (b : Uniform (resize A R U))
    {X : Type} {r n : X → ℕ} {u : X → Word} (x : X → Row)
    (i : ∀ z, Fin (U (n z))) (l : ∀ z, Length (U (n z)) (i z).val)
    (Q : Request r u n (fun z => (x z).1) (fun z => (x z).2))
    (I : Computes r u (digits fun z => (i z).val))
    (L : Computes r u (digits fun z => (l z).val)) :
    TerminalCircuitUniform.Generated (p := fun z => A.width (n z)) r u
      (fun z => arm P A R W (n z) (i z) (l z) (x z)) := by
  let p := fun z => A.width (n z)
  let k := fun z => W.extra (n z) (x z)
  have D := a.width.get Q.fit Q.security
  obtain ⟨K,V⟩ := W.uniform x Q
  have E := plus Q.fit D K
  have F : Commands r u (fun z => (padWord (k z) (A.prepare (n z) (x z).1 (x z).2)).map
      rawStep) := by
    simp only [ArgumentImplementationGrow.pad_raw]
    exact a.prepare Q
  have T := rail (w := fun z => W.steps (n z) (x z)) Q.fit E V
  refine ⟨E,number Q.fit 2,plus Q.fit I (number Q.fit 1),F,T.1,T.2,?_,?_,?_⟩
  · intro Y s w z H J Z
    have B := OwfCommit.StringCommitment.subrequest Q s H J
    let c := fun y => base (p (s y)) (k (s y)) (z y)
    have C := base_code (p := p ∘ s) (k := k ∘ s) z H (J.seq (D.restrict s)) Z
    have G := valid_code ok b (x ∘ s) (fun y => (l (s y)).val)
      (fun y => (l (s y)).property.2) c B (J.seq (L.restrict s)) C
    have M := J.seq (I.restrict s)
    have O := b.opening c (fun y => i (s y)) B C M
    have A' := OwfCommit.StringCommitment.earlier_code b (x ∘ s) (fun y => i (s y)) c B M C
    exact mark H (both H G (neg H O.1)) A'
  · intro Y s w z H J Z
    have B := OwfCommit.StringCommitment.subrequest Q s H J
    have Z' := (coordinates (i := z) H (J.seq (E.restrict s)) Z).1
    have C := base_code (p := p ∘ s) (k := k ∘ s) (fun y => forget (z y))
      H (J.seq (D.restrict s)) Z'
    have O := b.opening (fun y => base (p (s y)) (k (s y)) (forget (z y)))
      (fun y => i (s y)) B C (J.seq (I.restrict s))
    exact cat H O.1 O.2
  · intro Y s w z y H J Z B
    have T' := (coordinates (i := z) H (J.seq (E.restrict s)) Z).2
    exact accept (m := fun j => (i (s j)).val) (z := y) H B T'

end
end OwfCommit.LengthArm
