import V19ParentProofPlan
import V19TargetProofSchedule

/-! Reports retain the complete preceding public history, the emitted
mask and the new private sender control as separately readable words. -/
namespace OwfCommit.V19ParentProof

open ClassicalInteraction
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin
open V19RoutineProofMul (times)
open V19RoutineProofRelease (literal)
open V19RoutineProofHistory (History)
open V19RoutineProofTrace (record)
open V19CircuitProofPacket (cat)
open V19RoutineProofScan (wrap project)
open V19RoutineProofSequence (Data serial)
open V19HonestProofLayout (code)
open V19ResponderProofData (Access Serves)
open V19ResponderProofOption (encode byCode failed)
open V19TailProofCode (point sent)
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19UniformSender (Program)
open V19ResponderProofCompose (thenDo transform)
open V19TargetProofSchedule (Num)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false


def payload (r : Report) := GraphWire.frame (record r.1) ++ sent r.2
def save := encode payload

variable {X : Type} {r n k z : X → ℕ} {u c : X → Word} {t : X → Transcript}
    {o : X → Option Report} {v : X → Report} {q : X → Cursor}

theorem fields (input : Fits r u) (V : Computes r u (fun x => payload (v x))) :
    History r u (fun x => (v x).1) ∧ Computes r u (fun x => (v x).2.1) ∧
      Computes r u (fun x => (v x).2.2) := by
  obtain ⟨T,U⟩ := project (v := fun x => record (v x).1) (w := fun x => sent (v x).2) input V
  exact ⟨T,project input U⟩

theorem flag (input : Fits r u) (E : Computes r u (fun x => save (o x))) :
    Computes r u (fun x => [(o x).isSome]) :=
  V19ResponderProofOption.flag (o := o) (e := fun _ => payload) input E

theorem decode (input : Fits r u) (V : Computes r u (fun x => save (some (v x)))) :
    History r u (fun x => (v x).1) ∧ Computes r u (fun x => (v x).2.1) ∧
      Computes r u (fun x => (v x).2.2) :=
  fields (v := v) input (V19ResponderProofOption.payload (e := fun _ => payload) (f := v) input V)

theorem encode_mask {y : X → Option (Message × Message)}
    (input : Fits r u) (T : History r u t)
    (E : Computes r u (fun x => V19SendProofObserver.encode (y x))) :
    Computes r u (fun x => save (attach (t x) (y x))) := by
  have D := E.output (w := fun x => encode sent (y x)) (fun x => V19TailProofCode.sent_eq _)
  apply byCode (o := y) (e := fun _ => sent) input D
  · intro Y a p h P
    have H := input.restrict a
    exact (cat H (literal H [true]) (cat H (wrap H (T.restrict a)) P)).output
      (fun x => by rw [h x]; rfl)
  · intro Y a h
    exact (literal (input.restrict a) [false]).output (fun x => by rw [h x]; rfl)

theorem mask_serves (A : Program) (input : Fits r u) (N : Num r u n) (K : Num r u k)
    (Z : Num r u z) (Q : Computes r u (fun x => encode point (q x))) :
    Serves r u (fun x => mask A (n x) (k x) (z x) (q x)) (fun _ => 1) (fun _ => save) := by
  apply V19ResponderProofOption.serves (o := q) (e := fun _ => point) input Q
  · intro Y s w a y D h E
    simp only [h,mask]
    obtain ⟨T,U⟩ := V19TailProofCode.fields (q := y) D.fit E
    have H := V19SendProofServe.send A D.fit (D.get N) (D.get K) (D.get Z) T U
    apply transform (fun x => attach (y x).1) H
    intro Z l b g v L O
    exact encode_mask L.fit (L.get T) O
  · intro Y s w a D h
    simp only [h,mask]
    exact failed D.fit

end
end OwfCommit.V19ParentProof
