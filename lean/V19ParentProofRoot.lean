import V19SourceDeviceProofBind
import V19RecordProofRoot
import V19TargetProofFresh
import V19FiniteProofShort

/-! A bounded mask selects its own context. The stopped root service
therefore gives the required operation on the residual sender state. -/
namespace OwfCommit.V19ParentProofRoot

open ClassicalInteraction V19PublicKey
open V19StackProofCode (Word)
open V19GaugeProof (Run duration)
open V19SourceDeviceProof (Discards)
open V19FreshProofScheduled (count stop_pow)
open V19RecordProofRoot (Family)
open V19RoutineProofCalc
open V19RoutineProofRelease (literal)
open V19RoutineProofTrace (record)
open V19RoutineProofHistory (History)
open V19TargetProofSchedule (Num)
open V19ResponderProofData (Access Serves)
open V19CommonPhysicalRoot (select)
open V19UniformSender (interpreter)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule V19MotionProof.ipull
  V19CommonPhysicalRoot.masks V19RootRepairGate.callback V19RootTerminalEstimate.estimateAt
  V19PublicModelSchedule.trials V19FiniteGateCompiler.precision RecorderInstrument.Plan.liveStopped
  V19EndLiftProofSource.root V19FreshProofRead.live

theorem active {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
    (A : V19UniformSender.Program) (n : ℕ) (i : Fin ((V19Grid.schedule I.wire f).copies.count n))
    (t : Transcript) (m c : Message) (short : (record t).length + m.length + c.length ≤ 2^n) :
    (select I f (interpreter.circuit (V19PublicTheorem.protocol I.wire f) A n) n i t m c).isSome =
      true := by
  unfold select
  split
  · rfl
  · rename_i absent
    exact False.elim (absent (V19FiniteProofShort.mask_mem
      (V19PublicTheorem.protocol I.wire f) A (V19Grid.schedule I.wire f) n
      (V19Abort.rule I.wire f) _ short))

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {X : Type} {r n a b D k l L : X → ℕ} {u : X → Word}
    {normal : ∀ x, (V19Grid.schedule I.wire f).normal (n x) = true}
    {sign : X → Bool}
    {G : ∀ x, V19RootScheduledSetup.Parameters I f (n x) (normal x) (sign x) (a x)}
    {ctrl : ∀ x, (G x).circuit.Control → Word}
    {e : ∀ x, Fin (G x).circuit.memory ↪ Fin (2^D x)}
    (B : Family G ctrl L e r u b k l)
    (fit : ∀ x, Nat.clog 2 (count I f (n x) (a x)) ≤ k x)

local notation "S₀" => V19Grid.schedule I.wire f

def clock (I : Index F) (f : FunctionFamily d) (n a l precision : ℕ) :=
  1 + (count I f n a * (l + duration precision) + l)

def stop (x : X) (i : Fin ((S₀).copies.count (n x)))
    (t : Transcript) (m : Message) (c : (G x).circuit.Control) :
    Run (Fin (count I f (n x) (a x)) → Option (Bits (F.width (n x))))
      (2^D x) (k x) (clock I f (n x) (a x) (l x) ((G x).precision (b x))) :=
  V19FreshProofRead.live (F := F) (n := n x)
    (stop_pow I f (n x) (a x)) (fit x) (B.estimate x t m c i) (B.repair x t m c i)

theorem discards (x : X) (i : Fin ((S₀).copies.count (n x)))
    (t : Transcript) (m : Message) (c : (G x).circuit.Control)
    (bound : (record t).length + m.length + (ctrl x c).length ≤ L x)
    (ok : (select I f (G x).circuit (n x) i t m c).isSome = true) :
    Discards (e x) (stop B fit x i t m c) (V19EndLiftProofSource.root (G x) (b x) i t m c) :=
  V19SourceDeviceProof.stop (G x) (b x) i t m c (stop_pow I f (n x) (a x)) (fit x)
    (B.estimate x t m c i) (B.repair x t m c i) (e x)
    (B.correct x t m c i bound ok) (B.match_repair x t m c i bound ok)

theorem serves {Y : Type} {s : Y → ℕ} {v : Y → Word}
    (p : Y → X) (t : Y → Transcript) (m : Y → Message)
    (c : ∀ y, (G (p y)).circuit.Control) (i : ∀ y, Fin ((S₀).copies.count (n (p y))))
    (H : Access r u s v p) (T : History s v t) (M : Computes s v m)
    (U : Computes s v (fun y => ctrl (p y) (c y))) (J : Num s v (fun y => (i y).val))
    (P : Num r u D) (K : Num r u k) (bits : Num r u (fun x => F.width (n x)))
    (counted : Num r u (fun x => count I f (n x) (a x))) (time : Num r u l)
    (repair : Num r u (fun x => duration ((G x).precision (b x)))) :
    Serves s v (fun y => (stop B fit (p y) (i y) (t y) (m y) (c y)).plan)
      (fun y => clock I f (n (p y)) (a (p y)) (l (p y)) ((G (p y)).precision (b (p y))))
      (fun _ _ => []) := by
  have est := B.serves p t m c i H T M U J
  have cells := V19TargetProofFresh.live (F := F) (n := fun y => n (p y))
    (fun y => B.estimate (p y) (t y) (m y) (c y) (i y))
    (fun y => B.repair (p y) (t y) (m y) (c y) (i y))
    (fun y => stop_pow I f (n (p y)) (a (p y))) (fun y => fit (p y))
    H.fit (H.get P) (H.get K) (H.get bits) (H.get counted) (H.get time) (H.get repair) est
    (fun q z A V => B.repairs (fun w => p (q w)) (fun w => t (q w))
      (fun w => m (q w)) (fun w => c (q w)) (fun w => i (q w)) z
      (H.trans A) (A.get T) (A.get M) (A.get U) (A.get J) V)
  exact ⟨cells.command,fun _ _ A _ _ => literal A.fit []⟩

end
end OwfCommit.V19ParentProofRoot
