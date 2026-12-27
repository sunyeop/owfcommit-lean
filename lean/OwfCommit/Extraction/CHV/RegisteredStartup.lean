import OwfCommit.Recording.Estimates.CandidateDilationCertificate
import OwfCommit.Model.SenderMachine
import OwfCommit.Binding.FiniteFlagPhase

/-! Reuse the fixed sender's source word to prepare the native CHV input.
The source word's discarded register is retained as the purification. -/
namespace OwfCommit.CHVRegisteredStartup

open ClassicalInteraction Matrix NativeSenderOpening ProverInstruments RewindCircuit SimulatorCost
open GateOpening InverterGateError FiniteGateSet UniformInverter
open FiniteFlagPhase SZKPhaseToggle SZKPhaseColumns
open scoped Classical

set_option quotPrecheck false
set_option maxHeartbeats 1000000

noncomputable section

def startupVector {G H : GateSet} {m : ℕ} (L : Initialized G H 1 m) : OpeningSpace (m*L.workspace) :=
  WithLp.toLp 2 (fun j => L.targetColumns j 0)

theorem startupVector_entry {G H : GateSet} {m : ℕ} (L : Initialized G H 1 m) (j : Fin (m*L.workspace)) :
    startupVector L j = run L.target j (L.blank 0) := by
  change (run L.target * ProverResponseLaw.insert L.blank) j 0 = _
  simp [Matrix.mul_apply,ProverResponseLaw.insert,mul_ite]

theorem startupVector_reduced {G H : GateSet} {m : ℕ} (L : Initialized G H 1 m) :
    SourceRootReadout.reduced (PurifiedReadoutLaw.pureDensity (startupVector L)) =
      (evolve L.prepare.actual inputBlank).density := by
  change _ = (MeasuredGateError.channel m L.workspace L.targetColumns L.target_isometry).apply inputBlank.density
  rw [MeasuredGateError.channel_apply,inputBlank_density,Matrix.mul_one]
  ext i j : 1
  rw [OutputChannel.discard_apply_entry]
  simp only [SourceRootReadout.reduced, PurifiedReadoutLaw.pureDensity, Matrix.sum_apply, Matrix.submatrix_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_unique]
  rfl

theorem sender_reduced {G H : GateSet} {B : Circuit} (L : Sender G H B) :
    SourceRootReadout.reduced (PurifiedReadoutLaw.pureDensity (startupVector L.initial)) = B.initial.density := by
  rw [startupVector_reduced,L.initial_eq]

end

open private OwfCommit.SZKPhaseReflection.not_all_aux from OwfCommit.Simulation.Implementation.PhaseReflection
open private OwfCommit.FiniteFlagPhase.execPerm OwfCommit.FiniteFlagPhase.execPerm_apply
  from OwfCommit.Binding.FiniteFlagPhase

private def flips {q : ℕ} (bits : Bits q) : List (Toggle (Fin q)) :=
  ((List.finRange q).filter bits).map xToggle

private theorem flips_zero {q : ℕ} (bits : Bits q) : execute (flips bits) (fun _ => false) = bits := by
  funext i
  have update_x (j : Fin q) (x : Bits q) : (xToggle j).apply x = Function.update x j (!(x j)) := by
    simp [xToggle,Toggle.apply,update]
  rw [flips,OwfCommit.SZKPhaseReflection.not_all_aux xToggle update_x _
    ((List.nodup_finRange q).filter bits)]
  cases h : bits i <;> simp [List.mem_finRange,h]

/-- Prepare an addressed basis value from zero with at most one X per wire. -/
def loadBasis {q : ℕ} (j : Fin (2^q)) : WireWord q := reversibleWord (flips ((basis q).symm j))

theorem loadBasis_length {q : ℕ} (j : Fin (2^q)) : (loadBasis j).length ≤ q := by
  simpa [loadBasis,flips] using (List.length_filter_le ((basis q).symm j) (List.finRange q))

noncomputable section

private theorem loadBasis_column {q : ℕ} (i j : Fin (2^q)) :
    run (loadBasis j) i (zeroBasis q) = if i = j then 1 else 0 := by
  rw [loadBasis,reversibleWord_exact]
  change (if i = (basis q).permCongr (OwfCommit.FiniteFlagPhase.execPerm (flips ((basis q).symm j)))
    (basis q (fun _ => false)) then (1 : ℂ) else 0) = _
  simp only [Equiv.permCongr_apply,Equiv.symm_apply_apply,OwfCommit.FiniteFlagPhase.execPerm_apply,
    flips_zero,Equiv.apply_symm_apply]

private def castGates {p q : ℕ} (width : p = q) (W : List (Step gates p)) : List (Step gates q) :=
  width ▸ W

private theorem castGates_length {p q : ℕ} (width : p = q) (W : List (Step gates p)) :
    (castGates width W).length = W.length := by
  subst q
  rfl

private theorem run_cast_entry {p q : ℕ} (width : p = q) (W : List (Step gates p)) (i j : Fin q) :
    run (castGates width W) i j = run W (Fin.cast width.symm i) (Fin.cast width.symm j) := by
  subst q
  rfl

/-- Reuse the emitted preparation gates after loading their registered basis input. -/
def startupWord {G : GateSet} {m q : ℕ} (L : Initialized G gates 1 m) (width : m*L.workspace = 2^q) : WireWord q :=
  loadBasis (Fin.cast width (L.blank 0)) ++ castGates width L.target

theorem startupWord_column {G : GateSet} {m q : ℕ} (L : Initialized G gates 1 m) (width : m*L.workspace = 2^q)
    (i : Fin (2^q)) : run (startupWord L width) i (zeroBasis q) = startupVector L (Fin.cast width.symm i) := by
  rw [startupWord,run_append,Matrix.mul_apply]
  simp_rw [loadBasis_column,mul_ite,mul_one,mul_zero]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,run_cast_entry width,startupVector_entry]
  rfl

theorem startupWord_length {G : GateSet} {m q : ℕ} (L : Initialized G gates 1 m) (width : m*L.workspace = 2^q) :
    (startupWord L width).length ≤ q+L.target.length := by
  rw [startupWord,List.length_append,castGates_length]
  exact Nat.add_le_add_right (loadBasis_length _) _

end

section UniformSender

variable (P : BitProtocol) (u : SenderMachine.Program) (n : ℕ)

abbrev startupQubits := SenderMachine.width u n + (SenderMachine.source u n).word.env

private theorem source_width : 2^SenderMachine.width u n * 2^(SenderMachine.source u n).word.env =
    2^startupQubits u n := (Nat.pow_add 2 _ _).symm

def uniformWord : WireWord (startupQubits u n) :=
  let s := (SenderMachine.source u n).word
  loadBasis (Fin.cast (source_width u n) (s.blank 0)) ++ castGates (source_width u n) s.gates

noncomputable section

private abbrev registration := SenderMachine.registered P u n

theorem uniform_width : (SenderMachine.interpreter.circuit P u n).memory *
    (registration P u n).initial.workspace = 2^startupQubits u n := by
  change 2^SenderMachine.width u n * 2^(SenderMachine.source u n).word.env = _
  exact source_width u n

theorem uniformWord_registered : uniformWord u n = startupWord (registration P u n).initial (uniform_width P u n) := by
  change _ = loadBasis (Fin.cast (source_width u n) ((SenderMachine.source u n).word.blank 0)) ++
    castGates (source_width u n) (SenderMachine.initializeSource (SenderMachine.source u n)).target
  rw [SenderMachine.initializeSource_target]
  rfl

theorem uniformWord_column (j : Fin (2^startupQubits u n)) :
    run (uniformWord u n) j (zeroBasis (startupQubits u n)) =
      startupVector (registration P u n).initial (Fin.cast (uniform_width P u n).symm j) := by
  rw [uniformWord_registered P,startupWord_column]

theorem uniformWord_length : (uniformWord u n).length ≤ u.gates.fuel n := by
  rw [uniformWord,List.length_append,castGates_length]
  exact (Nat.add_le_add_right (loadBasis_length _) _).trans (SenderMachine.source_size u n)

end
end UniformSender

noncomputable section

open private OwfCommit.RewindCircuit.vectorize OwfCommit.RewindCircuit.unvectorize
  OwfCommit.RewindCircuit.vecIndex OwfCommit.RewindCircuit.vectorize_unvectorize
  OwfCommit.RewindCircuit.clm_extend_vectorize from OwfCommit.Simulation.RewindCircuit
open private OwfCommit.HeavyHistoryWorkspace.initialEmbed from OwfCommit.Recording.HeavySources.HistoryWorkspace
open private OwfCommit.HeavyOperationalRecorder.anchor from OwfCommit.Recording.HeavySources.OperationalRecorder
open private OwfCommit.HeavyPublicRecorder.stopPred from OwfCommit.Recording.HeavySources.PublicRecorder
open private OwfCommit.FreshRootSetup.slots from OwfCommit.Recording.Roots.FreshRootSetup
open PublicHashKey OperationalPooledCHV

private theorem lifted_reduced {a b r : ℕ} (A : Rect a b) (ψ : OpeningSpace (a*r)) :
    SourceRootReadout.reduced (PurifiedReadoutLaw.pureDensity (clm (extend r A) ψ)) =
      A * SourceRootReadout.reduced (PurifiedReadoutLaw.pureDensity ψ) * Aᴴ := by
  rw [PurifiedReadoutLaw.reduced_pureDensity,PurifiedReadoutLaw.reduced_pureDensity]
  have image : OwfCommit.RewindCircuit.unvectorize (clm (extend r A) ψ) =
      A * OwfCommit.RewindCircuit.unvectorize ψ := by
    calc
      _ = OwfCommit.RewindCircuit.unvectorize (clm (extend r A)
          (OwfCommit.RewindCircuit.vectorize (OwfCommit.RewindCircuit.unvectorize ψ))) := by
        rw [OwfCommit.RewindCircuit.vectorize_unvectorize]
      _ = _ := by
        rw [OwfCommit.RewindCircuit.clm_extend_vectorize]
        ext i j : 1
        simp only [OwfCommit.RewindCircuit.unvectorize,OwfCommit.RewindCircuit.vectorize,WithLp.ofLp_toLp,
          Function.comp_apply,Equiv.apply_symm_apply,Matrix.vec]
  unfold densityOf
  rw [image,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem retained_density {Y : Type} [Fintype Y] (B : Circuit) (J : Instrument Y B.memory)
    (W r : ℕ) (a : Fin r) :
    (HeavyWorkspaceSender.retainedCircuit B J W r a).initial.density =
      OwfCommit.HeavyHistoryWorkspace.initialEmbed J W r a * B.initial.density *
        (OwfCommit.HeavyHistoryWorkspace.initialEmbed J W r a)ᴴ := by
  rw [HeavyWorkspaceSender.retainedCircuit_initial]
  rfl

section Banks

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {k b : ℕ}

private abbrev sourceAnchor (X : Native I f n normal sign k b) :=
  letI : Fintype X.Outcome := X.finiteOutcome
  letI : Fintype X.Estimate := X.finiteEstimate
  OwfCommit.HeavyOperationalRecorder.anchor I f X.circuit n normal X.reflects sign X.factory X.blank k

private abbrev sourceSlots (I : Index F) (f : FunctionFamily d) (n k : ℕ) :=
  HeavyBankSize.capacity I f n (OwfCommit.HeavyPublicRecorder.stopPred I f n k+1)

private def sourceBank (X : Native I f n normal sign k b) : Rect X.circuit.memory X.recorder.circuit.memory :=
  OwfCommit.HeavyHistoryWorkspace.initialEmbed (sourceAnchor X) (sourceSlots I f n k) X.ref X.reference

private theorem sourceBank_initial (X : Native I f n normal sign k b) :
    X.recorder.circuit.initial.density = sourceBank X * X.circuit.initial.density * (sourceBank X)ᴴ :=
  retained_density X.circuit (sourceAnchor X) (sourceSlots I f n k) X.ref X.reference

variable (B : RootScheduledSetup.Parameters I f n normal sign k) (b : ℕ)

private abbrev scheduled : Native I f n normal sign k b := ((B.setup b).input b).native

private def rootBank : Rect B.circuit.memory (scheduled B b).circuit.memory :=
  OwfCommit.HeavyHistoryWorkspace.initialEmbed (B.trial none) (OwfCommit.FreshRootSetup.slots I f n k)
    B.rootRef B.rootReference

private theorem rootBank_initial : (scheduled B b).circuit.initial.density =
    rootBank B b * B.circuit.initial.density * (rootBank B b)ᴴ :=
  retained_density B.circuit (B.trial none) (OwfCommit.FreshRootSetup.slots I f n k) B.rootRef B.rootReference

/-- Insert exactly the source and root blank banks of the scheduled recorder,
retaining the original sender initialization's private output. -/
def scheduledVector {G H : GateSet} (L : Sender G H B.circuit) :
    OpeningSpace ((scheduled B b).recorder.circuit.memory * L.initial.workspace) :=
  clm (extend L.initial.workspace (sourceBank (scheduled B b) * rootBank B b)) (startupVector L.initial)

theorem scheduled_reduced {G H : GateSet} (L : Sender G H B.circuit) :
    SourceRootReadout.reduced (PurifiedReadoutLaw.pureDensity (scheduledVector B b L)) =
      (scheduled B b).recorder.circuit.initial.density := by
  rw [scheduledVector,lifted_reduced,sender_reduced,sourceBank_initial,rootBank_initial,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end Banks

open NativeCHVCompiler
open private OwfCommit.PooledInverterInstrument.nativeLength OwfCommit.PooledInverterInstrument.Length.dim
  OwfCommit.PooledInverterInstrument.Length.initial from OwfCommit.OneWayness.PooledInverterInstrument

/-- A circuit-generated vector together with its actual reduced state. -/
def Purification (r : ℕ) (input : (m : ℕ) × State m) : Type :=
  {ψ : OpeningSpace (input.1*r) // SourceRootReadout.reduced (PurifiedReadoutLaw.pureDensity ψ) = input.2.density}

section Family

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {sign : Bool} {k a : ℕ} {C : ℕ → ℕ+}
  (S : NativeCHVCompiler.Family I f sign k a C) (n : ℕ) (normal : (ProtocolGrid.schedule I.wire f).normal n = true)

private abbrev input := (S.measured.input n normal).native
private abbrev K := PooledInverterInstrument.native S

private theorem normal_initial : (⟨(K S).dim n,(K S).initial n⟩ : (m : ℕ) × State m) =
    ⟨(input S n normal).recorder.circuit.memory,(input S n normal).recorder.circuit.initial⟩ := by
  change (fun L => (⟨OwfCommit.PooledInverterInstrument.Length.dim L,
    OwfCommit.PooledInverterInstrument.Length.initial L⟩ : (m : ℕ) × State m))
      (OwfCommit.PooledInverterInstrument.nativeLength S n) = _
  rw [OwfCommit.PooledInverterInstrument.nativeLength,dite_eq_left normal]

def nativeStartup {G H : GateSet} (L : Sender G H (S.sender n normal).circuit) :
    Purification L.initial.workspace ⟨(K S).dim n,(K S).initial n⟩ := by
  refine (normal_initial S n normal).symm ▸ ?_
  exact ⟨scheduledVector (S.sender n normal) (S.measured.width n) L,
    scheduled_reduced (S.sender n normal) (S.measured.width n) L⟩

end Family

section Fixed

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (reflectionFor : ∀ u : SenderMachine.interpreter.Program,
    Reflection (I := I) (f := f) SenderMachine.interpreter u)
  (ideal : ∃ (cfg : CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
    CHVIdealBound.LowerBound (I := I) (f := f) cfg δ)
  (u : SenderMachine.Program) (sign : Bool) (k a n : ℕ)
  (normal : (ProtocolGrid.schedule I.wire f).normal n = true)

private abbrev fixedFamily := InverterTapeTheorem.family SenderMachine.interpreter reflectionFor ideal u sign k a
private abbrev fixedInstruments := PooledInverterInstrument.native (fixedFamily I f reflectionFor ideal u sign k a)

/-- No extra startup registration is needed for the fixed interpreter. Its
original source emitter supplies the purification of the native initial state. -/
def uniformNativeStartup : Purification (2^(SenderMachine.source u n).word.env)
    ⟨(fixedInstruments I f reflectionFor ideal u sign k a).dim n,
      (fixedInstruments I f reflectionFor ideal u sign k a).initial n⟩ :=
  nativeStartup (fixedFamily I f reflectionFor ideal u sign k a) n normal
    (SenderMachine.registered (PublicTheorem.protocol I.wire f) u n)

end Fixed

end
end OwfCommit.CHVRegisteredStartup
