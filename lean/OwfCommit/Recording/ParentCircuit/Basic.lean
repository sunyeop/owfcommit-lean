import OwfCommit.Recording.ParentCircuit.Schedule
import OwfCommit.Recording.ParentCircuit.Uniform
import OwfCommit.Recording.ParentCircuit.Law

/-! The complete parent interval of the selected copy, on the sender's
own memory. Its output length bound does not depend on the allocated
controller width. -/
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

open SenderMachine (memory observer interpreter)
open TrialSubspace (Run)
open ResponseSamplerEmbed (Realizes)
open WordAlgorithmSequence (count)
attribute [local irreducible] ProtocolGrid.schedule

section
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (P : BitProtocol) (A : Program)
    (I : Index F) (f : FunctionFamily d) (n : ℕ)
    (normal : (ProtocolGrid.schedule I.wire f).normal n = true)
    (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n))
    (t : Transcript) (c : Message) (k : ℕ)
    (cap : room A I f n normal i ≤ k)

local notation "rule₀" => ExchangeGrammar.rule I.wire f
local notation "first₀" => FreshParent.sourceCut I.wire f n normal i
local notation "mask₀" => PreKeyExecution.boundary (ProtocolGrid.schedule I.wire f) n i
local notation "rows₀" => schedule I f n normal i

def limit :=
  (encode point (some (t,c))).length +
    (rows₀).length * cost A n (room A I f n normal i) + 2*(observer A).fuel n

def run : Run (Option Report) (memory A n) k (ticks I f n normal i) :=
  ⟨execute A n k rule₀ first₀ mask₀ rows₀ (some (t,c)),
    execute_bounded A n k rule₀ (room_bound A I f n normal i k cap).1 first₀ mask₀ rows₀
      (some (t,c)) (room_bound A I f n normal i k cap).2⟩

theorem realizes :
    Realizes (Function.Embedding.refl (Fin (memory A n)))
      (run A I f n normal i t c k cap).plan (ticks I f n normal i)
      (HeavyParentInstrument.atCopy I f (interpreter.circuit P A n) n normal i (some (t,c))) :=
  execute_law P A n k rule₀ (room_bound A I f n normal i k cap).1 first₀ mask₀
    (ParentJobCoins.jobs I.wire f n normal i) (some (t,c)) (room_bound A I f n normal i k cap).2

theorem length_bound (hist : List (Bits k)) {r : Report}
    (eq : (run A I f n normal i t c k cap).plan.output hist = some r) :
    (record r.1).length + r.2.1.length + r.2.2.length ≤ limit A I f n normal i t c :=
  execute_size A n k rule₀ (PublicTheorem.protocol I.wire f) first₀ mask₀ rows₀
    (room_bound A I f n normal i (room A I f n normal i) le_rfl).2 (some (t,c)) hist eq
end

variable {X : Type} {r n k : X → ℕ} {u c : X → Word} {t : X → Transcript}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (A : Program)
    {normal : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true}
    {i : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x))}

theorem seed (input : Fits r u) (T : History r u t) (U : Computes r u c) :
    Computes r u (fun x => encode point (some (t x,c x))) :=
  cat input (literal input [true]) (HonestSuffixCode.make (q := fun x => (t x,c x)) input T U)

include C W

theorem limit_code (input : Fits r u) (N : Num r u n) (J : Num r u (fun x => (i x).val))
    (T : History r u t) (U : Computes r u c) :
    Num r u (fun x => limit A I f (n x) (normal x) (i x) (t x) (c x)) := by
  have L := schedule_data C W (f := f) (normal := normal) (i := i) input N J
  have B := (sizes C W A (f := f) (normal := normal) (i := i) input N J).1
  have charge := times input (count input L) (cost_code A input N B)
  have extra := times input (number input 2) (SenderCircuitUniform.sizes A input N).2.2.1
  exact plus input (plus input (HonestImplementationBits.len input (seed input T U)) charge) extra

include hf

theorem serves (input : Fits r u) (N : Num r u n) (J : Num r u (fun x => (i x).val))
    (T : History r u t) (U : Computes r u c) (K : Num r u k)
    (cap : ∀ x, room A I f (n x) (normal x) (i x) ≤ k x) :
    Serves r u (fun x => (run A I f (n x) (normal x) (i x) (t x) (c x) (k x) (cap x)).plan)
      (fun x => ticks I f (n x) (normal x) (i x)) (fun _ => save) := by
  have L := schedule_data C W (f := f) (normal := normal) (i := i) input N J
  obtain ⟨O,Z⟩ := clocks C W (f := f) (normal := normal) (i := i) input N J
  exact execute_serves hf C W A (q := fun x => some (t x,c x)) input N K O Z L
    (seed input T U) (fun x => (room_bound A I f (n x) (normal x) (i x) (k x) (cap x)).2)

end
end OwfCommit.ParentCircuit
