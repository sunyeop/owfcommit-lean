import V19RootScheduledSetup

/-! Instantiate the finite recorder on the original sender, using trivial
external reference registers and the standard basis blank. -/
namespace OwfCommit.V19PhysicalSender

open ProverInstruments NativeSenderOpening V19PublicKey V19RootScheduledSetup
open scoped Classical
noncomputable section

open private OwfCommit.V19FreshRootSetup.native OwfCommit.V19FreshRootSetup.slots from V19FreshRootSetup

private theorem dimension_pos {m : ℕ} (ρ : State m) : 0 < m := by
  cases m with
  | zero => have tr := ρ.normalized; simp [Matrix.trace] at tr
  | succ n => exact Nat.zero_lt_succ _

-- The bank enumeration need not send the pair of blank coordinates to index zero.
open ClassicalInteraction V19HeavyWorkspaceSender in
private def zeroBank {P X : Type} [Fintype P] [Fintype X] {m : ℕ}
    (family : P → Instrument (Option X) m) (anchor : P) (W r : ℕ)
    (reference : Fin r) (ρ : State m) :
    Fin (V19CommonPhysicalRoot.Bank family anchor W r) :=
  let J := V19HeavyCommonWorkspace.atPrefix family anchor
  (retainedLayout J W r).coordinates.symm
    (⟨0,dimension_pos ρ⟩,retainedBlank J W r reference)

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (n : ℕ) (h : (V19Grid.schedule I.wire f).normal n = true) (sign : Bool) (k : ℕ)
  (C : Circuit) (U : V19InstrumentReflection.Implementation C)

attribute [local irreducible] V19Grid.schedule V19CommonPhysicalRoot.masks
  V19PublicModelSchedule.trials V19HeavyCommonWorkspace.atPrefix V19CommonPhysicalRoot.nativeFamily
  V19FiniteProofPadding.mask V19FiniteProofPadding.stock Fintype.card in
def parameters : Parameters I f n h sign k where
  circuit := C
  reflects := U
  rootRef := 1
  rootReference := 0
  blank := zeroBank (OwfCommit.V19FreshRootSetup.native I f n h sign C U) none
    (OwfCommit.V19FreshRootSetup.slots I f n k) 1 0 C.initial
  sourceRef := 1
  sourceReference := 0

/-- An arbitrary finite sender already has this mathematical realization
by unitary completion. A uniform gate model can use its own realization. -/
def finite : Parameters I f n h sign k :=
  parameters I f n h sign k C (V19InstrumentReflection.finiteImplementation C)

end
end OwfCommit.V19PhysicalSender

