import OwfCommit.Recording.RecorderInstrument
import OwfCommit.Recording.SourceRootReadout
import OwfCommit.Recording.Coverage.RecordedRun

/-! Run a finite quantum recorder at the native sender's pre-key cut. The
classical list and the conditional private state accompany the same outcome. -/
namespace OwfCommit.PreKeyInstrument

open ClassicalInteraction Matrix NativeSenderOpening ProverInstruments RecorderInstrument
open SourceRootReadout SourceStopExecution KeyInjection PublicHashKey RecordedRun
open scoped Classical ENNReal ComplexOrder

noncomputable section

variable {F : NativeTargetHash.Family} {C : Circuit} {n W : ℕ}

section Instrument

variable {Y : Type} [Fintype Y] {m : ℕ}

/-- Keep the measured finite label and its exact conditional state. -/
def measured (I : Instrument Y m) (ρ : State m) : PMF (Y × State m) :=
  (Quantum.law I ρ).map fun y => (y, Quantum.posterior I ρ y)

theorem measured_labels (I : Instrument Y m) (ρ : State m) :
    (measured I ρ).map Prod.fst = Quantum.law I ρ := by
  rw [measured, PMF.map_comp]
  exact PMF.map_id _

theorem measured_posterior (I : Instrument Y m) (ρ : State m) {y : Y} {σ : State m}
    (h : (y,σ) ∈ (measured I ρ).support) :
    σ.density = (branchOperator I y ρ.density).trace.re⁻¹ • branchOperator I y ρ.density := by
  obtain ⟨out,supported,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  change (out,Quantum.posterior I ρ out) = (y,σ) at eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  let B := branchOperator I out ρ.density
  have positive : B.PosSemidef :=
    Matrix.posSemidef_sum _ fun j _ => ρ.positive.mul_mul_conjTranspose_same (I.kraus out j)
  have mass : Quantum.law I ρ out = ENNReal.ofReal B.trace.re := Quantum.law_apply I ρ out
  have nonzero : B.trace.re ≠ 0 := by
    intro zero
    exact (PMF.mem_support_iff _ _ |>.mp supported) (by rw [mass, zero, ENNReal.ofReal_zero])
  have unnormalized : B.trace.re • (Quantum.posterior I ρ out).density = B := by
    have hweight := Quantum.posterior_weight I ρ out
    rwa [mass, ENNReal.toReal_ofReal (Complex.nonneg_iff.mp positive.trace_nonneg).1] at hweight
  change _ = B.trace.re⁻¹ • B
  calc
    _ = B.trace.re⁻¹ • (B.trace.re • (Quantum.posterior I ρ out).density) := by
      rw [smul_smul, inv_mul_cancel₀ nonzero, one_smul]
    _ = _ := congrArg (B.trace.re⁻¹ • ·) unnormalized

/-- A pre-key operation chooses its circuit from public transcript and
classical control. The list is a classical record of its measured label. -/
def ofInstrument (instrument : Transcript → C.Control → Instrument Y C.memory)
    (save : Transcript → C.Control → Y → Slots F n W)
    (next : Transcript → C.Control → Y → C.Control) : Recorder F C n W where
  write t s := (measured (instrument t s.1) s.2).map fun out => (save t s.1 out.1,next t s.1 out.1,out.2)
  finite t s := by
    rw [measured, PMF.map_comp, PMF.support_map]
    exact (Set.toFinite _).image _

end Instrument

section Stopped

variable {Ω E A : Type} [Fintype Ω] [Fintype E] [Fintype A]

/-- Read the earlier successful candidates in chronological order. The
stopping estimate and the future verification trial contribute no entry. -/
def priorSlots (decode : A → Option (Bits (F.width n))) (stop : StoppedOutcome Ω E A W) : Slots F n W :=
  fun l => ((History.candidates stop.2.1.val stop.2.2.1)[l.val]?).bind decode

omit [Fintype Ω] [Fintype E] [Fintype A] in
theorem priorSlots_after (decode : A → Option (Bits (F.width n))) (stop : StoppedOutcome Ω E A W)
    (l : Fin W) (after : stop.2.1.val ≤ l.val) : priorSlots decode stop l = none := by
  have late := (History.candidates_length_le _ stop.2.2.1).trans after
  simp [priorSlots, List.getElem?_eq_none late]

/-- Use exactly the live root, earlier repairs and stopping estimate of a
recorder plan. The saved control may retain the measured stop for the next gate. -/
def ofLiveStopped [NeZero W] (plan : Transcript → C.Control → Plan Ω E A C.memory)
    (decode : A → Option (Bits (F.width n)))
    (next : Transcript → C.Control → StoppedOutcome Ω E A W → C.Control) : Recorder F C n W :=
  ofInstrument (fun t c => (plan t c).liveStopped W) (fun _ _ => priorSlots decode) next

/-- Decode the plan's serialized candidates at the native target width. -/
def ofLiveStoppedWire [NeZero W] (plan : Transcript → C.Control → Plan Ω E A C.memory)
    (wire : A → Message) (next : Transcript → C.Control → StoppedOutcome Ω E A W → C.Control) :
    Recorder F C n W :=
  ofLiveStopped plan (fun a => InteractiveHashing.decodeBits (F.width n) (wire a)) next

end Stopped

section Sender

variable {d : ℕ → ℕ} (I : Index F) (f : FunctionFamily d) (C : Circuit) (R : PublicStop.Rule) (n : ℕ)

private abbrev S := ProtocolGrid.schedule I.wire f
variable (i : Fin ((S I f).copies.count n))

private abbrev fixed : Bits ((S I f).setup n).keyWidth := fun _ => false

/-- Prepare the recorded slots and retained state on a fixed key before
the selected challenge can appear. All other receiver coins are retained. -/
def beforeKey (rec : Recorder F C n W) (rest : Rest (S I f) n i) :
    PMF (Slots F n W × SenderStages.View C) :=
  (cutView I f C R n i (inject (S I f) n i (fixed I f n) rest)).bind (record rec)

private theorem cutView_fixed (normal : (S I f).normal n = true) (tape : Tape (S I f) n) :
    cutView I f C R n i tape =
      cutView I f C R n i (inject (S I f) n i (fixed I f n) (layout (S I f) n i tape).2) := by
  let p := layout (S I f) n i tape
  have same : inject (S I f) n i p.1 p.2 = tape := (layout (S I f) n i).symm_apply_apply tape
  calc
    _ = cutView I f C R n i (inject (S I f) n i p.1 p.2) := congrArg (cutView I f C R n i) same.symm
    _ = _ := SenderPreKey.run_before C n (S I f) R i normal p.1 (fixed I f n) p.2 _ le_rfl

/-- Draw the native key after the fixed-key recorder and run the real
sender's suffix on the resulting state. This gives the joint physical law. -/
theorem joint_beforeKey (rec : Recorder F C n W) (normal : (S I f).normal n = true) :
    joint I f C R n i rec =
      (PMF.uniformOfFintype (Rest (S I f) n i)).bind fun rest =>
        (beforeKey I f C R n i rec rest).bind fun saved =>
          (Index.keys F n).bind fun key =>
            let tape := inject (S I f) n i (send I f n key) rest
            (suffix I f C R n i tape saved.2).map fun terminal => (saved.1,tape,terminal) := by
  let after (saved : Slots F n W × SenderStages.View C) (tape : Tape (S I f) n) :=
    (suffix I f C R n i tape saved.2).map fun terminal => (saved.1,tape,terminal)
  refine Eq.trans ?_ (native_replay I f n i (beforeKey I f C R n i rec) after)
  unfold joint
  congr 1
  funext tape
  rw [beforeKey, PMF.bind_bind, ← cutView_fixed I f C R n i normal tape]

end Sender

end
end OwfCommit.PreKeyInstrument
