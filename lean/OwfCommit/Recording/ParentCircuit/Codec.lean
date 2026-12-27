import OwfCommit.Recording.ParentCircuit.Plan
import OwfCommit.Hashing.TargetReduction.Schedule

/-! Reports retain the complete preceding public history, the emitted
mask and the new private sender control as separately readable words. -/
namespace OwfCommit.ParentCircuit

open ClassicalInteraction
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin
open WordAlgorithmMul (times)
open WordAlgorithmRelease (literal)
open WordAlgorithmHistory (History)
open WordAlgorithmTrace (record)
open GateArithmeticPacket (cat)
open WordAlgorithmScan (wrap project)
open WordAlgorithmSequence (Data serial)
open HonestImplementationLayout (code)
open ResponseSamplerData (Access Serves)
open ResponseSamplerOption (encode byCode failed)
open HonestSuffixCode (point sent)
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open SenderMachine (Program)
open ResponseSamplerCompose (thenDo transform)
open TargetReductionSchedule (Num)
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
  ResponseSamplerOption.flag (o := o) (e := fun _ => payload) input E

theorem decode (input : Fits r u) (V : Computes r u (fun x => save (some (v x)))) :
    History r u (fun x => (v x).1) ∧ Computes r u (fun x => (v x).2.1) ∧
      Computes r u (fun x => (v x).2.2) :=
  fields (v := v) input (ResponseSamplerOption.payload (e := fun _ => payload) (f := v) input V)

theorem encode_mask {y : X → Option (Message × Message)}
    (input : Fits r u) (T : History r u t)
    (E : Computes r u (fun x => SenderCircuitObserver.encode (y x))) :
    Computes r u (fun x => save (attach (t x) (y x))) := by
  have D := E.output (w := fun x => encode sent (y x)) (fun x => HonestSuffixCode.sent_eq _)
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
  apply ResponseSamplerOption.serves (o := q) (e := fun _ => point) input Q
  · intro Y s w a y D h E
    simp only [h,mask]
    obtain ⟨T,U⟩ := HonestSuffixCode.fields (q := y) D.fit E
    have H := SenderCircuitServe.send A D.fit (D.get N) (D.get K) (D.get Z) T U
    apply transform (fun x => attach (y x).1) H
    intro Z l b g v L O
    exact encode_mask L.fit (L.get T) O
  · intro Y s w a D h
    simp only [h,mask]
    exact failed D.fit

end
end OwfCommit.ParentCircuit
