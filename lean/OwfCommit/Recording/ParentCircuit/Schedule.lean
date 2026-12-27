import OwfCommit.Recording.ParentCircuit.Plan
import OwfCommit.Extraction.JobIntervals.Schedule

/-! Generate precisely the ordered parent portion of the public tree
traversal. The serialized list also bounds every sampled row's width. -/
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

open HonestImplementationPlan (plan)
open HonestImplementationOrder (parents parent_eq)
open HonestImplementationTraverse (Emit Traversal)
open WordAlgorithmSequence (count)
open WordAlgorithmSum (numEq)
open HonestImplementationPrograms (build)
attribute [local irreducible] ProtocolGrid.schedule

section
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (A : Program) (I : Index F)
    (f : FunctionFamily d) (n : ℕ) (normal : (ProtocolGrid.schedule I.wire f).normal n = true)
    (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n))

def schedule := plan (ParentJobCoins.jobs I.wire f n normal i)
def ticks := (schedule I f n normal i).length*3+1
def room := A.gates.fuel n + (serial code (schedule I f n normal i)).length

theorem room_bound (k : ℕ) (cap : room A I f n normal i ≤ k) :
    A.gates.fuel n ≤ k ∧ Ready (schedule I f n normal i) k :=
  ⟨(Nat.le_add_right _ _).trans cap,ready _ _ ((Nat.le_add_left _ _).trans cap)⟩
end

variable {X : Type} {r n : X → ℕ} {u : X → Word}

theorem traversal {S : X → NativeHonestTree.Shape}
    (input : Fits r u) (D : Traversal r u S) :
    Data r u (fun _ => code) (fun x => plan (NativeTape.Reader.firstParents (S x))) := by
  apply HonestImplementationLayout.build (l := fun x => NativeTape.Reader.firstParents (S x)) input
  intro b
  have E : Emit r u (fun _ => parents (HonestImplementationLayout.program b)) := by
    intro Y p v a P Q h U _ V _ leaf
    cases leaf
    · exact HonestImplementationLayout.node h b V
    · exact literal h []
  exact (D.run input E true).output fun _ => parent_eq _ _

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (C : Code I) (W : WidthCode d) (A : Program)
    {normal : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true}
    {i : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x))}

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "rows₀" => (fun x => schedule I f (n x) (normal x) (i x))
include C W

theorem schedule_data (input : Fits r u) (N : Num r u n) (J : Num r u (fun x => (i x).val)) :
    Data r u (fun _ => code) rows₀ := by
  have cal := build f C W input N
  have pos := HonestImplementationSlots.position (S).copies (j := i) input cal.repetitions J
  let ok := fun x => (ProtocolGrid.normal_iff I.wire f (n x)).mp (normal x)
  have G := HonestImplementationTraverse.scheduled (f := f) C W input N ok
    (i := fun x => ((S).copies.pair (n x) (i x)).1) pos
  exact traversal input G

theorem sizes (input : Fits r u) (N : Num r u n) (J : Num r u (fun x => (i x).val)) :
    Num r u (fun x => room A I f (n x) (normal x) (i x)) ∧
    Num r u (fun x => ticks I f (n x) (normal x) (i x)) := by
  have L := schedule_data C W (f := f) (normal := normal) (i := i) input N J
  exact ⟨plus input (SenderCircuitUniform.sizes A input N).2.1 (HonestImplementationBits.len input L),
    plus input (times input (count input L) (number input 3)) (number input 1)⟩

theorem clocks (input : Fits r u) (N : Num r u n) (J : Num r u (fun x => (i x).val)) :
    Num r u (fun x => FreshParent.sourceCut I.wire f (n x) (normal x) (i x)) ∧
    Num r u (fun x => PreKeyExecution.boundary S (n x) (i x)) := by
  have cal := build f C W input N
  have start := times input J cal.span
  have m := SourceTag.pivots_code input N (WordAlgorithmWidth.invoke W input N)
  have num := SourceJobEndpoint.sites C W f input N
  have L := times input num (times input (number input 2) m)
  have rounds : Num r u (fun x => SourceCompletion.sourceRounds I.wire f (n x) (normal x) (i x)) :=
    numEq L (fun x => (SourceCompletion.sourceRounds_eq I.wire f (n x) (normal x) (i x)).symm)
  exact ⟨plus input start rounds,plus input start cal.first⟩

end
end OwfCommit.ParentCircuit
