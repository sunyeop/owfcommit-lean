import V19RootScheduledSetup

/-! Instantiate the finite recorder on the original sender, using trivial
external reference registers and the standard basis blank. -/
namespace OwfCommit.V19PhysicalSender

open ProverInstruments NativeSenderOpening V19PublicKey V19RootScheduledSetup
noncomputable section

open private OwfCommit.V19FreshRootSetup.native OwfCommit.V19FreshRootSetup.slots from V19FreshRootSetup

private theorem dimension_pos {m : ℕ} (ρ : State m) : 0 < m := by
  cases m with
  | zero => have tr := ρ.normalized; simp [Matrix.trace] at tr
  | succ n => exact Nat.zero_lt_succ _

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (n : ℕ) (h : (V19Grid.schedule I.wire f).normal n = true) (sign : Bool) (k : ℕ)
  (C : Circuit) (U : V19InstrumentReflection.Implementation C)

def parameters : Parameters I f n h sign k where
  circuit := C
  reflects := U
  rootRef := 1
  rootReference := 0
  blank := ⟨0,dimension_pos
    (V19CommonPhysicalRoot.init (OwfCommit.V19FreshRootSetup.native I f n h sign C U) none
      (OwfCommit.V19FreshRootSetup.slots I f n k) 1 0 C.initial)⟩
  sourceRef := 1
  sourceReference := 0

/-- An arbitrary finite sender already has this mathematical realization
by unitary completion. A uniform gate model can use its own realization. -/
def finite : Parameters I f n h sign k :=
  parameters I f n h sign k C (V19InstrumentReflection.finiteImplementation C)

end
end OwfCommit.V19PhysicalSender

