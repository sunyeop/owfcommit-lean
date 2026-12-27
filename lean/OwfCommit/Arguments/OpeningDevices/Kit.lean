import OwfCommit.Recording.Controller.Kit
import OwfCommit.Recording.TrialWires.FinalController
import OwfCommit.Recording.TrialSubspace.Codec

/-! Three fields on one coherent word. Only the checked label is
measured coarsely. Repair consults the original label, and a terminal
read recovers the witness from the same basis record. -/
namespace OwfCommit.OpeningDevice

open ClassicalInteraction RepairOperation TrialSubspace
open TrialSubspace.Bank (Factors up label active slotRepair)
open TrialWireValid (start live size)
open TrialWireNested (Tag both)
open TrialWireLayout (Recorded wires)
open TrialWireCompare (cost)
open TrialWireFinish (CoarseBits AcceptBit block coarseExact)
open TrialWireReport (state)
open TrialWireFinalController (Pair Terminal program)
open RecorderControllerKit (Kit)
open TrialSubspace.Emit (cellCode cellDecode cell_inverse Decoder)
open SourceStopExecution.Recorder (Record)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false


structure Fields (p j g q n k : ℕ) where
  kit : Kit p j g q k
  checked : Fin q ↪ Fin j
  witness : Fin (n+1) ↪ Fin j

variable {p j g q n k d i b : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

def Fields.withLabel (F : Fields p j g q n k) : Kit p j g q k :=
  { F.kit with r := F.checked }

variable (F : Fields p j g q n k) (code : Record i b ↪ Bits q)
    (decode : Bits q → Record i b)

def Fields.terminal : Terminal i b (p+j+2+(g+2)) k n where
  plan := { F.kit.components code decode with read := (F.withLabel.components code decode).read }
  read v := cellDecode (v ∘ block p g F.witness)

structure Carries (J : Instrument X d) (E : Instrument Y d) (dim : 2^p = d)
    (raw checked : Option X → Record i b) (result : Option X → Option (Bits n))
    (accept : Y → Bool) : Prop where
  tags : ∃ (t : Tag J j) (u : Tag E g), Recorded J dim t F.kit.W ∧ Recorded E dim u F.kit.A ∧
    CoarseBits J t (label J raw) code F.kit.r ∧
    CoarseBits J t (label J checked) code F.checked ∧
    CoarseBits J t (label J result) (cellCode n) F.witness ∧
    AcceptBit J E u accept F.kit.a

theorem Carries.valid
    (J : Instrument X d) (E : Instrument Y d) (dim : 2^p = d)
    (raw checked : Option X → Record i b) (result : Option X → Option (Bits n))
    (accept : Y → Bool) (inv : ∀ z, decode (code z) = z)
    (C : Carries F code J E dim raw checked result accept) :
    ∃ a b old, TrialSubspace.Valid J (active J E) (label J raw) accept
        (start dim j g) a b { (F.terminal code decode).plan with read := old } ∧
      Reads a (label J checked) (F.terminal code decode).plan.read ∧
      ∀ v, (F.terminal code decode).read (state (a v)) = label J result v := by
  obtain ⟨t,u,hj,he,R,S,A,H⟩ := C.tags
  have small : q ≤ k := by
    have r := F.kit.time
    unfold cost at r
    omega
  refine ⟨live J dim t g,both J E dim t u,(F.kit.components code decode).read,?_,?_,?_⟩
  · exact make_valid J E dim t u _ _ code decode F.kit.r F.kit.a F.kit.W F.kit.A
      hj he inv R H F.kit.timeJ F.kit.timeE F.kit.freeJ F.kit.freeE F.kit.time
  · exact coarseExact J dim t _ code decode F.checked small inv S
  · intro v
    have e : state (live J dim t g v) ∘ block p g F.witness = cellCode n (label J result v) :=
      (congrArg (fun f : Bits (j+2) => f ∘ (fun l => OpeningNativeControl.dataWire (F.witness l)))
        (TrialWireSpans.live_front (k := g) J dim t v)).trans (A v)
    change cellDecode (state (live J dim t g v) ∘ block p g F.witness) = _
    rw [e,cell_inverse]

end
end OwfCommit.OpeningDevice
