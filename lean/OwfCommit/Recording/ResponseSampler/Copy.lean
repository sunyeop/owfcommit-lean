import OwfCommit.Recording.ResponseSampler.Branch
import OwfCommit.Recording.ResponseSampler.Embed

/-! Each physical copy can consume pre-sampled local coins and a pre-sampled slot. -/
namespace OwfCommit.ResponseSamplerCopy

open Filter NativeTargetHash
open PublicHashKey (Index)
open FairTapeMachine (Code append WidthCode)
open UniformInverter (backend)
open LengthPreservingHashRead (observe)
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open ProverInstruments HeavyParentInstrument UniformCollision
open UniformCollisionBackend ResponseSamplerTrial
open PendingSelection (decodePosition)
open PermutationDecoder (binary)

open ResponseSamplerBranch
open ResponseSamplerEmbed (route)
open KeyInjection (Tape Rest layout)
open PrivateStopping (Recording Predicate Active)
open NativeSenderOpening (Circuit)

variable {d : ℕ → ℕ} {F : Family} (I : Index F) (f : FunctionFamily d)
  {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (n : ℕ)

private abbrev S := ProtocolGrid.schedule I.wire f

variable (i : Fin ((S I f).copies.count n)) (w : ℕ)
    (choose : Predicate D (S I f) n) (active : Active (S I f) n)
    (slots : D.Memory → Fin ((S I f).copies.count n) → RecordedRun.Slots F n (2^w))
    (dummy : Bits (F.width n)) (read : Terminal I f C n) (feed : Choose F n)

def resumeWith (z : Rest (S I f) n i) (l : Fin (2^w)) (a : Option (SavedLabel D)) :
    Program (Option (Bits (pairWidth F n))) C.memory :=
  let x := (a.bind (fun m => slots m.packet.memory i l)).getD dummy
  route (copySecond D n R I f i w choose active slots read (feed x) x (z,a,l))
    (Option.map (append x))

def fixed (tape : Tape (S I f) n) (slot : Bits w) :
    Program (Option (Bits (pairWidth F n))) C.memory :=
  let z := (layout (S I f) n i tape).2
  (prepare D (S I f) n R choose active i z).continueWith
    (resumeWith I f D R n i w choose active slots dummy read feed z (binary _ slot))

theorem labels_route {X Y : Type} {m : ℕ} (P : Program X m) (g : X → Y) (ρ : State m) :
    ((route P g).run ρ).map Prod.fst = (P.run ρ).map (fun p => g p.1) := by
  rw [Program.run_labels]
  change PMF.map (g ∘ P.report) (SourceStopExecution.Quantum.law P.instrument ρ) = _
  rw [← PMF.map_comp,← Program.run_labels,PMF.map_comp]
  rfl

theorem copy :
    kernel (F := F) (n := n) C.initial (copyFirst D n R I f i w choose active slots dummy)
      (copySecond D n R I f i w choose active slots read) feed =
    (PMF.uniformOfFintype (Tape (S I f) n)).bind fun tape =>
      (PMF.uniformOfFintype (Bits w)).bind fun slot =>
        ((fixed I f D R n i w choose active slots dummy read feed tape slot).run C.initial).map Prod.fst := by
  rw [kernel,copyFirst,Program.run_continueWith,localCoins,Program.run_continueWith,
    fairBits,Program.run_draw,PMF.bind_map,PMF.bind_bind,PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext tape
  dsimp only [Function.comp_apply,fixed]
  rw [Program.run_pure,PMF.pure_bind,Program.run_continueWith,PMF.bind_bind]
  simp only [Program.run_continueWith,PMF.map_bind]
  conv_rhs => rw [PMF.bind_comm]
  apply congrArg (PMF.bind _)
  funext out
  rw [slotCoins,fairBits,Program.run_continueWith,Program.run_draw,PMF.bind_map,
    PMF.bind_bind,PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext slot
  simp only [Function.comp_apply,Program.run_pure,PMF.pure_bind,resumeWith,labels_route]

end
end OwfCommit.ResponseSamplerCopy
