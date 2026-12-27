import OwfCommit.Hashing.TargetReduction.Update
import OwfCommit.Protocol.HonestImplementation.Programs
import OwfCommit.Hashing.KeyInjection
import OwfCommit.Circuits.Gates.FiniteGateCompiler

/-! Realize the inserted public key as a single serialized row replacement. The branch bit, tree coins and all other rows are preserved exactly. -/
namespace OwfCommit.TargetReductionWires

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift index source extended)
open GateArithmeticPacket (cat)
open LengthPreservingHashEndpoint (Instance)
open HonestImplementationBits (dot width)
open TargetReductionLinear (MatrixKey linear affine)
open TargetReductionProduct (Blocks Keys digest)
open TwoPhaseCommitment (splitTape)
open TargetReductionMatrix
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open WordAlgorithmSum (logTwo numEq)
open PendingSelection (padded)
open HonestImplementationPrograms (build)
open OrderedPublic (publicCount repetitionCount)
open TargetReductionUpdate (update)
open FairTapeMachine (append)
open KeyInjection (Tape layout read_inject)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable (A : TwoPhaseCommitment.Schedule) (m : ℕ) (i : Fin (A.copies.count m))
    (newKey : Bits (A.setup m).keyWidth) (v : Tape A m)

def patch : Bits (A.copies.receiverWidth m) :=
  let old := A.copies.receiverTape m v i
  let tail := (splitTape (A.setup m).keyWidth (1 + A.treeReceiver m) old).2
  append newKey tail

theorem packed :
    NativeTargetHash.pack (A.copies.receiverTape m v) = v :=
  NativeTargetHash.pack.apply_symm_apply v

theorem changed :
    NativeTargetHash.pack (Function.update (A.copies.receiverTape m v) i
      (patch A m i newKey v)) =
        KeyInjection.inject A m i newKey (layout A m i v).2 := by
  let w := KeyInjection.inject A m i newKey (layout A m i v).2
  obtain ⟨a,b,c,d⟩ := read_inject A m i newKey (layout A m i v).2
  suffices H : Function.update (A.copies.receiverTape m v) i
      (patch A m i newKey v) = A.copies.receiverTape m w by
    rw [H,packed]
  funext j
  by_cases eq : j = i
  · subst j
    rw [Function.update_self]
    apply ((A.setup m).receiverTapeEquiv (receiver := A.treeReceiver m)).injective
    rw [TwoPhaseCommitment.CopySetup.receiverTapeEquiv_apply (A.setup m) (A.copies.receiverTape m w i)]
    dsimp only [w]
    rw [a,b,c]
    unfold patch TwoPhaseCommitment.CopySetup.receiverTapeEquiv
    simp only [Equiv.trans_apply,NormalizationInput.split_append]
    rfl
  · rw [Function.update_of_ne eq]
    exact (d ⟨j,eq⟩).symm

variable {X : Type} {r n : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F}
    (f : FunctionFamily d) (C : Code I) (W : WidthCode d)

local notation "S" => ProtocolGrid.schedule I.wire f

include C W

theorem inject {i : ∀ x, Fin ((S).copies.count (n x))}
    {key : ∀ x, Bits ((S).setup (n x)).keyWidth}
    {tape : ∀ x, Tape S (n x)}
    (h : Fits r u) (N : Num r u n) (J : Num r u (fun x => (i x).val))
    (K : BitCode r u key) (T : BitCode r u tape) :
    BitCode r u (fun x => KeyInjection.inject S (n x) (i x) (key x)
      (layout S (n x) (i x) (tape x)).2) := by
  have D := build f C W h N
  let rows := fun x => (S).copies.receiverTape (n x) (tape x)
  have M : BitCode r u (fun x => NativeTargetHash.pack (rows x)) :=
    T.output fun x => congrArg List.ofFn (packed S _ (tape x)).symm
  have R := read_row (M := rows) (i := i) h M J D.recvWidth
  have U := (NormalizationInput.pieces (a := fun x => ((S).setup (n x)).keyWidth)
    (v := fun x => rows x (i x)) h (plus h (number h 1) D.receiver) R).2
  have P : BitCode r u (fun x => patch S (n x) (i x) (key x) (tape x)) :=
    (cat h K U).output (fun _ => (FairTapeMachine.append_cells ..).symm)
  exact (update (M := rows) (i := i) h D.count J M P).output
    (fun x => congrArg List.ofFn (changed S _ (i x) (key x) (tape x)))

omit C W in
theorem cast_cells {b c : ℕ} (e : b = c) (v : Bits c) :
    List.ofFn ((Equiv.cast (congrArg Bits e)).symm v) = List.ofFn v := by
  subst c
  rfl

omit C W in
theorem send {bits : ∀ x, Bits (I.wire.width (n x))}
    (K : BitCode r u bits) :
    BitCode r u (fun x => KeyInjection.send I f (n x) (I.wire.read (n x) (bits x))) := by
  apply K.output
  intro x
  simp only [KeyInjection.send,I.send_read]
  exact (cast_cells (ProtocolGrid.keyWidth I.wire f (n x)) (bits x)).symm

theorem external {i : ∀ x, Fin ((S).copies.count (n x))}
    {bits : ∀ x, Bits (I.wire.width (n x))} {tape : ∀ x, Tape S (n x)}
    (h : Fits r u) (N : Num r u n) (J : Num r u (fun x => (i x).val))
    (K : BitCode r u bits) (T : BitCode r u tape) :
    BitCode r u (fun x => KeyInjection.inject S (n x) (i x)
      (KeyInjection.send I f (n x) (I.wire.read (n x) (bits x)))
      (layout S (n x) (i x) (tape x)).2) :=
  inject f C W (i := i) (tape := tape) h N J (send f (bits := bits) K) T

end
end OwfCommit.TargetReductionWires
