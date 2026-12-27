import OwfCommit.Recording.Roots.FreshParent
import OwfCommit.Protocol.HonestImplementation.Programs

/-! The selected tree has the same row tape charges at every public
threshold. Its source and first-phase widths can both be read from
the original uniform schedule. -/
namespace OwfCommit.SourceCoinsWidths

open TwoPhaseCommitment SharedCommitment NativeSenderOpening
open PublicHashKey (Index)
open KeyInjection (Tape)
open UnreadCoins (Earlier Later Past Future splitTree join join_selected join_early join_late
  blankFuture firstWidth firstWidth_le)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false

open NativeHonestTree (Shape NodeSpec)
open NativeTape.Reader (table firstSources firstParents)
open HonestImplementationLevels (rows costJobs table_cost first flat)
open HonestImplementationCalendar (charge phase coins row_eq all_levels)
open ThresholdParameters (depth tree output Grid)
open FreshParent (sourceWidth)

theorem charges : rows = charge coins := by
  funext p
  exact row_eq p.challenges p.outputWidth

theorem source_regular (spec : ℕ → NodeSpec × NodeSpec) (d start : ℕ) :
    costJobs rows (firstSources (Shape.regular spec d start)) = 7^d * rows (spec 0).1 := by
  induction d generalizing start with
  | zero => simp [Shape.regular,firstSources,costJobs]
  | succ d ih =>
    simp only [Shape.regular,firstSources,flat,ih,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,pow_succ]
    ac_rfl

theorem source_tree {n N : ℕ} (d : ℕ) (θ : Grid n N) (h : output n 0 < n) (hN : 0 < N) :
    (table (firstSources (tree d θ h hN))).width =
      N*7^depth n * coins (max n d) (output n 0) := by
  rw [table_cost,tree]
  simp only [Shape.thresholdTree,firstSources,flat,source_regular,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  rw [Nat.mul_assoc,charges]
  rfl

theorem first_tree {n N : ℕ} (d : ℕ) (θ : Grid n N) (h : output n 0 < n) (hN : 0 < N) :
    let T := tree d θ h hN
    (table (firstSources T ++ firstParents T)).width = phase coins n d N := by
  dsimp only
  rw [table_cost,charges,first]
  exact all_levels d θ h hN coins false

attribute [local irreducible] ProtocolGrid.schedule

section Native
variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (I : Index F) (f : FunctionFamily d)
    (n : ℕ)
local notation "A" => ProtocolGrid.schedule I.wire f

theorem selected_source (normal : (A).normal n = true) (i : Fin ((A).copies.count n)) :
    sourceWidth I.wire f n normal i =
      ((A).inputPred n+1) * 7^depth n * coins (max n (d n)) (output n 0) := by
  rw [ProtocolGrid.inputPred_eq I.wire f]
  let ok := (ProtocolGrid.normal_iff I.wire f n).mp normal
  exact source_tree (d n) (ProtocolGrid.thresholdAt I.wire f n ok ((A).copies.pair n i).1) ok
    (Nat.zero_lt_succ _)

theorem selected_first (normal : (A).normal n = true) (i : Fin ((A).copies.count n)) :
    firstWidth I.wire f n normal i = phase coins n (d n) ((A).inputPred n+1) := by
  rw [ProtocolGrid.inputPred_eq I.wire f]
  let ok := (ProtocolGrid.normal_iff I.wire f n).mp normal
  exact first_tree (d n) (ProtocolGrid.thresholdAt I.wire f n ok ((A).copies.pair n i).1) ok
    (Nat.zero_lt_succ _)

end Native

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open FairTapeMachine (WidthCode)
open IndexedWireHash (Code)
open WordAlgorithmSum (numEq logTwo)
open GateArithmeticPacket (cat)
open HonestImplementationPrograms (build)

open HonestImplementationCompute (bound7 out)
open HonestImplementationMeasure (measure receiver)

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} {I : Index F} {f : FunctionFamily d}
    {X : Type} {r n : X → ℕ} {u : X → Word} (C : Code I) (W : WidthCode d)
local notation "A" => ProtocolGrid.schedule I.wire f

include C W in
theorem leaves {normal : ∀ x, (A).normal (n x) = true} {i : ∀ x, Fin ((A).copies.count (n x))}
    (input : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun x => sourceWidth I.wire f (n x) (normal x) (i x)) := by
  have D := WordAlgorithmWidth.invoke W input N
  have L := plus input (build f C W input N).root (number input 1)
  have p := septenary input (logTwo input N) (bound7 input N)
  have Y := HonestImplementationMeasure.receiver input (maximum input N D) (out input N (number input 0))
  exact numEq (times input (times input L p) Y) (fun x =>
    (selected_source I f (n x) (normal x) (i x)).symm)

include C W in
theorem stage {normal : ∀ x, (A).normal (n x) = true} {i : ∀ x, Fin ((A).copies.count (n x))}
    (input : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun x => firstWidth I.wire f (n x) (normal x) (i x)) := by
  have D := WordAlgorithmWidth.invoke W input N
  have L := plus input (build f C W input N).root (number input 1)
  exact numEq (measure input N D L HonestImplementationMeasure.receiver)
    (fun x => (selected_first I f (n x) (normal x) (i x)).symm)

include C in
theorem key (input : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun x => ((A).setup (n x)).keyWidth) :=
  numEq (IndexedHashCircuitEval.widths C input N).1 (fun x => (ProtocolGrid.keyWidth I.wire f (n x)).symm)

end
end OwfCommit.SourceCoinsWidths
