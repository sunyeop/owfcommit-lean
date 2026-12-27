import OwfCommit.Recording.RootCircuit.Uniform
import OwfCommit.Extraction.ReceiverCoins.Root

/-! Uniform tape assembly from independent key and receiver blocks.
The selected branch is true, exactly as in the resampled instrument. -/
namespace OwfCommit.RootCircuitReceiver

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmBit
open GateArithmeticPacket (cat)
open HonestImplementationPrograms (build)
open FairTapeMachine (WidthCode)
open IndexedWireHash (Code)
open ResponseSamplerData (Serves Access)
open RootCircuitUniform (draw_bits)
open RootCircuitDraw (draw sample rows tree)
open TrialSubspace (Run)
open PublicHashKey (Index)
open KeyInjection (Tape)
open ResampledTrial (keyTape)
open SourceCoinsRow (unpack)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

attribute [local irreducible] ProtocolGrid.schedule

variable {X : Type} {r k p n l : X → ℕ} {u : X → Word}
  {β : X → Type} {enc : ∀ x, β x → Word}
  {F : NativeTargetHash.Family} {d : ℕ → ℕ} {I : Index F} {f : FunctionFamily d}
  {i : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x))}
  {h : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true}
  (C : Code I) (W : WidthCode d)

local notation "A" => ProtocolGrid.schedule I.wire f

private theorem cast_bits {a b : ℕ} (e : a = b) (z : Bits b) :
    List.ofFn ((Equiv.cast (congrArg Bits e)).symm z) = List.ofFn z := by
  subst b
  rfl

include C W in
theorem tape (key : ∀ x, Bits (I.wire.width (n x)))
    (second : ∀ x, Bits (tree I f (n x) (i x) (h x)))
    (later : ∀ x, Bits (rows I f (n x) (i x)))
    (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val))
    (K : Computes r u (fun x => List.ofFn (key x)))
    (T : Computes r u (fun x => List.ofFn (second x)))
    (L : Computes r u (fun x => List.ofFn (later x))) :
    Computes r u (fun x => List.ofFn (keyTape I f (n x) (i x) (h x)
      (I.wire.read (n x) (key x)) (second x)
      (unpack (i x) ((A).copies.receiverWidth (n x)) (later x)))) := by
  have D := build f C W input N
  have F₁ := SourceCoinsWidths.stage (f := f) (normal := h) (i := i) C W input N
  have E := uniformBits input (times input D.recvWidth J) false
  have Q := cat input K (cat input (literal input [true])
    (cat input (uniformBits input F₁ false) T))
  apply (cat input E (cat input Q L)).output
  intro x
  refine Eq.trans ?_ (SourceCoinsRoot.layout I f (n x) (h x) (i x) true
    (KeyInjection.send I f (n x) (I.wire.read (n x) (key x))) (second x) (later x)).symm
  rw [KeyInjection.send,cast_bits (ProtocolGrid.keyWidth I.wire f (n x)),I.send_read]

include C W in
theorem serves (fit : ∀ x, RootCircuitDraw.Fits I f (n x) (i x) (h x) (k x))
    (Q : ∀ x, Tape A (n x) → Run (β x) (2^p x) (k x) (l x))
    (input : Fits r u) (P : Computes r u (digits p)) (K : Computes r u (digits k))
    (N : Computes r u (digits n)) (J : Computes r u (digits fun x => (i x).val))
    (next : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (a : Y → X)
      (b : ∀ y, Tape A (n (a y))), Access r u s v a →
        Computes s v (fun y => List.ofFn (b y)) →
        Serves s v (fun y => (Q (a y) (b y)).plan)
          (fun y => l (a y)) (fun y => enc (a y))) :
    Serves r u (fun x => (sample I f (n x) (i x) (h x) (fit x) (Q x)).plan)
      (fun x => 1+(1+(1+l x))) enc := by
  have M := (IndexedHashCircuitEval.widths C input N).1
  have D := build f C W input N
  have F₁ := SourceCoinsWidths.stage (f := f) (normal := h) (i := i) C W input N
  have T := minus input D.receiver F₁
  have L := times input (minus input D.count (plus input J (number input 1))) D.recvWidth
  unfold sample
  apply draw_bits (l := fun x => 1+(1+l x)) (fun x => (fit x).key)
    (fun x => I.wire.read (n x)) _ input P K M
  intro Y s v a key H B
  apply draw_bits (l := fun y => 1+l (a y)) (fun y => (fit (a y)).second)
    (fun _ => id) _ H.fit (H.get P) (H.get K) (H.get T)
  intro Z r' u' b second G U
  have G' := H.trans G
  apply draw_bits (l := fun z => l (a (b z))) (fun z => (fit (a (b z))).later)
    (fun z => unpack (i (a (b z))) ((A).copies.receiverWidth (n (a (b z)))))
    _ G'.fit (G'.get P) (G'.get K) (G'.get L)
  intro V q w c later D' E
  have O := G'.trans D'
  apply next (fun z => a (b (c z))) _ O
  exact tape (f := f) (i := fun z => i (a (b (c z)))) (h := fun z => h (a (b (c z))))
    C W (fun z => key (b (c z))) (fun z => second (c z)) later O.fit
    (O.get N) (O.get J) ((G.trans D').get B) (D'.get U) E

end
end OwfCommit.RootCircuitReceiver
