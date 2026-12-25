import V19RecordProofProgram
import V19RecordProofRoot

/-! Correctness and computability of a fresh-root repair built from
one measured guess, its independent verdict, and the public trial. -/
namespace OwfCommit.V19RecordProofRootKit

open ClassicalInteraction V19GaugeProof V19MotionProof
open V19RecordProofRequest (Query Prefix Packed Fresh RootInput cost fuel)
open V19RecordProofProgram (Devices Generates Allocation)
open V19RecordProofKit (Certified)
open V19GaugeProof.Emit (cellCode cellDecode cell_inverse cell_decoder)
open V19FreshProofSlot (good)
open V19FreshProofRead (RecordMatch)
open V19AdaptiveProofTrial (Tagged)
open V19SlotProofValid (start)
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin
open V19TargetProofSchedule (Num)
open V19ResponderProofData (Access Serves)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false

abbrev Clock (d : ℕ) := 2*(V19UniformEstimateCutoff.pairs d + 1)+1
abbrev Value (d : ℕ) := V19HeavyInstalledEstimate.rawValue (V19UniformEstimateCutoff.pairs d)
abbrev Threshold (d : ℕ) := V19PublicRepairSchedule.η d / 2
abbrev Test (d : ℕ) (y : Option (Fin (Clock d))) := good (Value d) (Threshold d) y

abbrev Enquiry {X : Type} (L c m : X → ℕ) := Fresh L c (Clock ∘ m)

abbrev Board {X : Type} (L c m p n : X → ℕ) :=
  Devices p (fun x => n x+1) (Query.x (L := L) (c := c)) (Fresh.q (e := Clock ∘ m))

variable {X : Type} {r L c m p n j g k : X → ℕ} {u : X → Word}
    {B : Board L c m p n} (h : Allocation B j g k)

def repair (z : Enquiry L c m) :=
  recorded ((h.kit z).components (cellCode (n z.q.x)) (@cellDecode (n z.q.x))) (m z.q.x)

theorem correct (z : Enquiry L c m)
    (trial : Instrument (Option (Bits (n z.q.x))) (2^p z.q.x))
    (estimate : Unit → Instrument (Option (Fin (Clock (m z.q.x)))) (2^p z.q.x))
    (T : ∃ J, Same J trial ∧ Tagged (B.trial z) rfl J (cellCode (n z.q.x)))
    (V : ∃ I, Same I (estimate ()) ∧
      Tagged (B.test z) rfl I (fun v _ => Test (m z.q.x) z.y v)) :
    RecordMatch trial estimate (Value (m z.q.x)) (Threshold (m z.q.x)) (m z.q.x) z.y
      (start (p := p z.q.x) rfl (j z.q.x) (g z.q.x)) (repair h z) := by
  obtain ⟨J,H,A⟩ := T
  obtain ⟨I,G,F⟩ := V
  have law := V19RecordProofKit.paired (B.trial z) (B.test z)
    (h.enough z).left (h.enough z).right (h.enough z).trial (h.enough z).estimate
    (h.left z.q.x) (h.right z.q.x) (h.enough z).compare
    J I Option.join (Test (m z.q.x) z.y) (cellCode (n z.q.x)) A F rfl
  exact V19RecordProofKit.repair (h.kit z) I rfl J trial H estimate G
    (Value (m z.q.x)) (Threshold (m z.q.x)) (m z.q.x) z.y
    (cellCode (n z.q.x)) (@cellDecode (n z.q.x)) cell_inverse law

variable {v : Query L c → Word} {w : Enquiry L c m → Word}
   (A : Generates B r u v w) (J : Num r u j) (G : Num r u g) (K : Num r u k)

attribute [local irreducible] V19GaugeProof.recorded V19RecordProofKit.Kit.components

include A h J G K in
theorem serves (M : Num r u m) (N : Num r u n) :
    Serves (fuel r) w (fun z => (repair h z).plan) (fun z => duration (m z.q.x))
      (fun _ t => List.ofFn (V19RecordProofCodec.cell t)) := by
  have I := A.query.trans A.request
  have U := V19RecordProofProgram.uniform A h J G K
  unfold repair
  exact V19RecordProofKit.Uniform.recorded (T := h.kit)
    (Z := fun z : Enquiry L c m => Option (Bits (n z.q.x))) (f := fun z => m z.q.x)
    (code := fun z => cellCode (n z.q.x)) (decode := fun z => @cellDecode (n z.q.x))
    U A.request.fit (I.get M) (cell_decoder (n := fun z : Enquiry L c m => n z.q.x) (I.get N))

end
end OwfCommit.V19RecordProofRootKit
