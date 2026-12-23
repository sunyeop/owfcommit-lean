import V19CHVInitialMixture
import V19CHVPhysicalTarget
import SourceRootReadout

/-! A common sender register for the ideal CHV analysis. Preparation
paths may use differently sized sender registers. Direct sum retains the
path label, with the original preparation weight in its density block. -/
namespace OwfCommit.V19CHVSetupBound

open Matrix ClassicalInteraction V19HeavyParentInstrument V19CHVBlockwise
open scoped Classical ComplexOrder MatrixOrder

noncomputable section

/-- A binary projective response to a public row. -/
structure Sender (d : ℕ) where
  gate : Transcript → Message → Operator d
  read : Transcript → Bool → Operator d
  gate_gram : ∀ H row, (gate H row)ᴴ * gate H row = 1
  projective : ∀ H b, (read H b)ᴴ * read H b = read H b
  complete : ∀ H, read H false + read H true = 1

namespace Sender

variable {d : ℕ} (S : Sender d)

def instrument (H : Transcript) (row : Message) : Instrument Bool d where
  rank _ := 1
  kraus b _ := S.read H b * S.gate H row
  complete := by
    simp only [Fintype.sum_unique, Fintype.sum_bool, Matrix.conjTranspose_mul]
    have gram (b : Bool) : (S.gate H row)ᴴ * (S.read H b)ᴴ * (S.read H b * S.gate H row) =
        (S.gate H row)ᴴ * S.read H b * S.gate H row := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc (S.gate H row)ᴴ, S.projective]
    rw [gram, gram, ← Matrix.add_mul, ← Matrix.mul_add, add_comm (S.read H true),
      S.complete, Matrix.mul_one, S.gate_gram]

def rows {w : ℕ} (H : Transcript) (pos : ℕ) (h : Bits w) : Program (Option (Bool × Unit)) d where
  Path := Bool
  pathFintype := inferInstance
  instrument := S.instrument H (InteractiveHashing.encodeRow pos h)
  report b := some (b, ())

variable {Setup : Type} [Fintype Setup] [DecidableEq Setup] {dim : Setup → ℕ} {total : ℕ}
  (index : Fin total ≃ Σ i, Fin (dim i)) (family : ∀ i, Sender (dim i))

/-- The setup label controls each row unitary and response projector and
remains in the register. -/
def directSum : Sender total where
  gate H row := join index (fun i => (family i).gate H row)
  read H b := join index (fun i => (family i).read H b)
  gate_gram H row := by
    rw [← join_adjoint, ← join_mul, ← join_one index]
    exact congrArg (join index) (funext fun i => (family i).gate_gram H row)
  projective H b := by
    rw [← join_adjoint, ← join_mul]
    exact congrArg (join index) (funext fun i => (family i).projective H b)
  complete H := by
    rw [← join_add, ← join_one index]
    exact congrArg (join index) (funext fun i => (family i).complete H)

private def rowBlocks {w : ℕ} (H : Transcript) (pos : ℕ) :
    RowBlocks index ((directSum index family).rows (w := w) H pos) where
  kraus i h b j := ((family i).rows H pos h).instrument.kraus b j
  joined h b _ := (join_mul index (fun i => (family i).read H b)
    (fun i => (family i).gate H (InteractiveHashing.encodeRow pos h))).symm

variable (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2)

def rewind {w : ℕ} (H : Transcript) (pos : ℕ) (y : Bits (w+1)) (h : Bits w) (coin : Bool) : Operator d :=
  (V19CHVIdealStrategy.rewindInstrument (S.rows H pos) η hp hu y).kraus
    ⟨h,coin,xor (V19CHVIdealStrategy.want y h) coin⟩ (0 : Fin 1)

def record {w : ℕ} (H : Transcript) (pos : ℕ) (label : Option (Bits (w+1))) : Operator d :=
  (V19CHVIdealStrategy.record (S.rows H pos) η hp hu).instrument.kraus label (0 : Fin 1)

/-- The actual public Rewind Kraus operators decompose even though the
normalizer is computed on the entire common register. -/
theorem rewind_directSum {w : ℕ} (H : Transcript) (pos : ℕ) (y : Bits (w+1)) (h : Bits w) (coin : Bool) :
    (directSum index family).rewind η hp hu H pos y h coin =
      join index (fun i => (family i).rewind η hp hu H pos y h coin) :=
  V19CHVBlockwise.rewind_kraus index (rowBlocks index family H pos) η hp hu y
    ⟨h,coin,xor (V19CHVIdealStrategy.want y h) coin⟩ (0 : Fin 1)

/-- Successful Record labels and abort both decompose. -/
theorem record_directSum {w : ℕ} (H : Transcript) (pos : ℕ) (label : Option (Bits (w+1))) :
    (directSum index family).record η hp hu H pos label =
      join index (fun i => (family i).record η hp hu H pos label) :=
  V19CHVBlockwise.record_kraus index (rowBlocks index family H pos) η hp hu label (0 : Fin 1)

local notation "pb" => V19CHVPublicSchedule.pullback
local notation "advance" => V19CHVPublicSchedule.advance
local notation "Plan" => V19CHVPublicSchedule.Plan

def rewindEffect {w : ℕ} (H : Transcript) (pos : ℕ) (y : Bits (w+1)) (E : Bits w → Operator d) :
    Operator d :=
  ∑ h, pb (S.rewind η hp hu H pos y h false) (E h)

def switchEffect {w : ℕ} (H : Transcript) (pos : ℕ) (E : Bits (w+1) → Bits w → Operator d) : Operator d :=
  ∑ z, pb (S.record η hp hu H pos (some z)) (S.rewindEffect η hp hu H pos z (E z))

private theorem pullback_join (K E : ∀ i, Operator (dim i)) :
    pb (join index K) (join index E) = join index (fun i => pb (K i) (E i)) := by
  simp only [V19CHVPublicSchedule.pullback, join_adjoint, join_mul]

theorem rewindEffect_directSum {w : ℕ} (H : Transcript) (pos : ℕ) (y : Bits (w+1))
    (E : Bits w → ∀ i, Operator (dim i)) :
    (directSum index family).rewindEffect η hp hu H pos y (fun h => join index (E h)) =
      join index (fun i => (family i).rewindEffect η hp hu H pos y (fun h => E h i)) := by
  simp only [rewindEffect, rewind_directSum, pullback_join, join_sum]

theorem switchEffect_directSum {w : ℕ} (H : Transcript) (pos : ℕ)
    (E : Bits (w+1) → Bits w → ∀ i, Operator (dim i)) :
    (directSum index family).switchEffect η hp hu H pos (fun z h => join index (E z h)) =
      join index (fun i => (family i).switchEffect η hp hu H pos (fun z h => E z h i)) := by
  simp only [switchEffect, record_directSum, rewindEffect_directSum, pullback_join, join_sum]

/-- Backward effect for Construction 4.8 on an arbitrary common binary
sender, with the classical original target fixed only in the score. -/
def effect (k p : ℕ) (terminal : Transcript → Operator d)
    (n : ℕ) : Plan n → Transcript → Bits (k+n) → Operator d :=
  Nat.rec
    (motive := fun n => Plan n → Transcript → Bits (k+n) → Operator d)
    (fun _ H _ => terminal H)
    (fun remaining next plan H y =>
      let pos := p + H.length
      match plan with
      | none => S.rewindEffect η hp hu H pos y fun h => next none (advance p H y h) (Fin.tail y)
      | some i => Fin.cases
          (S.switchEffect η hp hu H pos (w := k+remaining) fun z h => next none (advance p H z h) (Fin.tail z))
          (fun j => S.rewindEffect η hp hu H pos y fun h => next (some j) (advance p H y h) (Fin.tail y)) i)
    n

private theorem effect_none (k p : ℕ) (terminal : Transcript → Operator d)
    (n : ℕ) (H : Transcript) (y : Bits (k+(n+1))) :
    S.effect η hp hu k p terminal (n+1) none H y =
      S.rewindEffect η hp hu H (p + H.length) y fun h =>
        S.effect η hp hu k p terminal n none (advance p H y h) (Fin.tail y) := rfl

private theorem effect_now (k p : ℕ) (terminal : Transcript → Operator d)
    (n : ℕ) (H : Transcript) (y : Bits (k+(n+1))) :
    S.effect η hp hu k p terminal (n+1) (some 0) H y =
      S.switchEffect η hp hu H (p + H.length) fun z h =>
        S.effect η hp hu k p terminal n none (advance p H z h) (Fin.tail z) := rfl

private theorem effect_later (k p : ℕ) (terminal : Transcript → Operator d)
    (n : ℕ) (j : Fin n) (H : Transcript) (y : Bits (k+(n+1))) :
    S.effect η hp hu k p terminal (n+1) (some j.succ) H y =
      S.rewindEffect η hp hu H (p + H.length) y fun h =>
        S.effect η hp hu k p terminal n (some j) (advance p H y h) (Fin.tail y) := rfl

theorem effect_zero (k p : ℕ) (n : ℕ) (plan : Plan n) (H : Transcript) (y : Bits (k+n)) :
    S.effect η hp hu k p (fun _ => 0) n plan H y = 0 := by
  induction n generalizing H with
  | zero => rfl
  | succ n ih =>
    cases plan with
    | none => simp [effect_none, ih, rewindEffect, V19CHVPublicSchedule.pullback]
    | some s =>
      refine Fin.cases ?_ (fun j => ?_) s
      · simp [effect_now, ih, switchEffect, rewindEffect, V19CHVPublicSchedule.pullback]
      · simp [effect_later, ih, rewindEffect, V19CHVPublicSchedule.pullback]

theorem effect_directSum (k p : ℕ) (terminal : Transcript → ∀ i, Operator (dim i))
    (n : ℕ) (plan : Plan n) (H : Transcript) (y : Bits (k+n)) :
    (directSum index family).effect η hp hu k p (fun H => join index (terminal H)) n plan H y =
      join index (fun i => (family i).effect η hp hu k p (fun H => terminal H i) n plan H y) := by
  induction n generalizing H with
  | zero => rfl
  | succ n ih =>
    cases plan with
    | none => simp only [effect_none, ih, rewindEffect_directSum]
    | some s =>
      refine Fin.cases ?_ (fun j => ?_) s
      · simp only [effect_now, ih, switchEffect_directSum]
      · simp only [effect_later, ih, rewindEffect_directSum]

end Sender

section Trace

variable {Setup : Type} [Fintype Setup] [DecidableEq Setup] {dim : Setup → ℕ} {total : ℕ}
  (index : Fin total ≃ Σ i, Fin (dim i))

theorem trace_join (A : ∀ i, Operator (dim i)) : (join index A).trace = ∑ i, (A i).trace := by
  rw [show (join index A).trace = (blockDiagonal' A).trace from index.sum_comp (fun i => blockDiagonal' A i i)]
  exact Matrix.trace_blockDiagonal' _

theorem score_join (E ρ : ∀ i, Operator (dim i)) :
    (join index E * join index ρ).trace = ∑ i, (E i * ρ i).trace := by
  rw [← join_mul, trace_join]

variable {X : Type} {d : ℕ} (P : Program X d) (initial : ProverInstruments.State d)

open SourceRootReadout V19CHVBranchTransport
open private OwfCommit.SourceRootReadout.trace_unitReference from SourceRootReadout

/-- Prepare one common normalized sender state from all actual paths,
including abort. Each path uses its own isometric bank initialization. -/
def prepare {dims : P.Path → ℕ} {sumDim : ℕ} (layout : Fin sumDim ≃ Σ i, Fin (dims i))
    (J : ∀ i, Matrix (Fin (dims i)) (Fin d) ℂ) (iso : ∀ i, (J i)ᴴ * J i = 1) :
    ProverInstruments.State sumDim where
  density := join layout (fun i => embed (J i) (branchOperator P.instrument i initial.density))
  positive := join_psd layout _ (by
    intro i
    apply Matrix.PosSemidef.mul_mul_conjTranspose_same
    exact Matrix.posSemidef_sum _ (fun k _ => initial.positive.mul_mul_conjTranspose_same _))
  normalized := by
    rw [trace_join]
    have trace (i : P.Path) : (embed (J i) (branchOperator P.instrument i initial.density)).trace =
        (P.instrument.branch i (unitReference initial.density)).trace := by
      rw [unitReference_branch, OwfCommit.SourceRootReadout.trace_unitReference, embed,
        Matrix.trace_mul_comm, ← Matrix.mul_assoc, iso, Matrix.one_mul]
    simp only [trace, P.instrument.sum_branch_trace, OwfCommit.SourceRootReadout.trace_unitReference, initial.normalized]

end Trace

section Public

open V19CHVGlobalPadding V19CHVHistoryRouter V19CHVPublicResponse
open private OwfCommit.V19CHVPaddedRead.coords OwfCommit.V19CHVPaddedRead.represent
  OwfCommit.V19CHVPaddedRead.represent_mul OwfCommit.V19CHVPaddedRead.represent_star
  OwfCommit.V19CHVPaddedRead.represent_add OwfCommit.V19CHVPaddedRead.represent_one
  from V19CHVPaddedRead
open private OwfCommit.V19CHVBranchTransport.fromFinite from V19CHVBranchTransport
open private OwfCommit.V19CHVIdealStrategy.weight OwfCommit.V19CHVIdealStrategy.count
  OwfCommit.V19CHVIdealStrategy.stepKraus from V19CHVIdealStrategy

attribute [local instance] nodeFintype
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {Q : Type} (P : (pos w : ℕ) → Q → Bits w → Program (Option (Bool × Q)) d)
  {r k p : ℕ} {q : Q}

local notation "G" => Global P r k p q
local notation "repr" => OwfCommit.V19CHVPaddedRead.represent P (r := r) (k := k) (p := p) (q := q)
local notation "A" => OwfCommit.V19CHVPaddedRead.coords P (r := r) (k := k) (p := p) (q := q)

def publicSender : Sender (Fintype.card G) where
  gate H row := repr (publicGate P H row)
  read H b := repr (V19CHVPublicResponse.read P H b)
  gate_gram H row := by
    rw [← OwfCommit.V19CHVPaddedRead.represent_star, ← OwfCommit.V19CHVPaddedRead.represent_mul,
      publicGate_gram, OwfCommit.V19CHVPaddedRead.represent_one]
  projective H b := by
    rw [← OwfCommit.V19CHVPaddedRead.represent_star, ← OwfCommit.V19CHVPaddedRead.represent_mul,
      V19CHVPublicResponse.projective]
  complete H := by
    rw [← OwfCommit.V19CHVPaddedRead.represent_add, V19CHVPublicResponse.complete,
      OwfCommit.V19CHVPaddedRead.represent_one]

local notation "S₀" => publicSender P (r := r) (k := k) (p := p) (q := q)

private theorem publicSender_instrument (H : Transcript) (row : Message) :
    (S₀).instrument H row = V19CHVPublicInstrument.instrument P H row := by
  unfold Sender.instrument V19CHVPublicInstrument.instrument
  congr 1
  funext b i
  exact (OwfCommit.V19CHVPaddedRead.represent_mul P (V19CHVPublicResponse.read P H b) (publicGate P H row)).symm

private theorem publicSender_rows {w : ℕ} (H : Transcript) (row : Bits w) :
    (S₀).rows H (p + H.length) row = V19CHVPublicInstrument.publicRows P H row := by
  unfold Sender.rows V19CHVPublicInstrument.publicRows V19CHVPublicInstrument.rows
  congr 1
  exact publicSender_instrument P H _

variable (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2)

private theorem publicSender_rewind {w : ℕ} (H : Transcript) (y : Bits (w+1)) (h : Bits w) (coin : Bool) :
    (S₀).rewind η hp hu H (p + H.length) y h coin =
      repr (V19CHVPublicSchedule.rewindKraus P η H y h coin) := by
  let R := (S₀).rows (w := w) H (p + H.length)
  let T := V19CHVPublicInstrument.publicRows P (r := r) (k := k) (p := p) (q := q) (w := w) H
  let b := xor (V19CHVIdealStrategy.want y h) coin
  let rate := Real.sqrt (OwfCommit.V19CHVIdealStrategy.weight η coin / OwfCommit.V19CHVIdealStrategy.count w)
  let B : Matrix G G ℂ := V19CHVPublicResponse.read P H b
  let U : Matrix G G ℂ := publicGate P H (InteractiveHashing.encodeRow (p+H.length) h)
  have same : R = T := funext (publicSender_rows P H)
  have grams := congrArg (fun rows => V19CHVIdealStrategy.coinGram rows η y) same
  rw [V19CHVPublicSchedule.rewindKraus_indexed P η hp hu H y h coin]
  change _ * (CFC.sqrt (V19CHVIdealStrategy.coinGram R η y))⁻¹ =
    _ * (CFC.sqrt (V19CHVIdealStrategy.coinGram T η y))⁻¹
  rw [grams]
  change (if b = b then rate • (repr B * repr U) else 0) * _ =
    (if b = b then rate • repr (B * U) else 0) * _
  rw [← OwfCommit.V19CHVPaddedRead.represent_mul]

private theorem publicSender_record {w : ℕ} (H : Transcript) (z : Option (Bits (w+1))) :
    (S₀).record η hp hu H (p + H.length) z =
      repr (V19CHVPublicFineRead.recordKraus P H η hp hu z) := by
  let R := (S₀).rows (w := w) H (p + H.length)
  let T := V19CHVPublicInstrument.publicRows P (r := r) (k := k) (p := p) (q := q) (w := w) H
  let K (rows : Bits w → Program (Option (Bool × Unit)) (Fintype.card G)) :=
    (V19CHVIdealStrategy.record rows η hp hu).instrument.kraus z (0 : Fin 1)
  have same : R = T := funext (publicSender_rows P H)
  change K R = _
  rw [same]
  ext i j : 1
  simp [K, V19CHVPublicFineRead.recordKraus, OwfCommit.V19CHVBranchTransport.fromFinite,
    OwfCommit.V19CHVPaddedRead.represent, T, V19CHVPublicInstrument.record]

private theorem repr_pullback (K E : Matrix G G ℂ) :
    V19CHVPublicSchedule.pullback (repr K) (repr E) = repr (V19CHVPublicSchedule.pullback K E) := by
  simp only [V19CHVPublicSchedule.pullback, OwfCommit.V19CHVPaddedRead.represent_mul,
    OwfCommit.V19CHVPaddedRead.represent_star]

private theorem repr_sum {Z : Type} [Fintype Z] (M : Z → Matrix G G ℂ) :
    (∑ z, repr (M z)) = repr (∑ z, M z) := by
  ext i j : 1
  simp [Matrix.sum_apply, OwfCommit.V19CHVPaddedRead.represent]

private theorem publicSender_rewindEffect {w : ℕ} (H : Transcript) (y : Bits (w+1))
    (E : Bits w → Matrix G G ℂ) :
    (S₀).rewindEffect η hp hu H (p + H.length) y (fun h => repr (E h)) =
      repr (V19CHVPublicSchedule.rewindEffect P η H y E) := by
  simp only [Sender.rewindEffect, V19CHVPublicSchedule.rewindEffect, publicSender_rewind, repr_pullback, repr_sum]

private theorem publicSender_switchEffect {w : ℕ} (H : Transcript) (E : Bits (w+1) → Bits w → Matrix G G ℂ) :
    (S₀).switchEffect η hp hu H (p + H.length) (fun z h => repr (E z h)) =
      repr (V19CHVPublicSchedule.switchEffect P η hp hu H E) := by
  simp only [Sender.switchEffect, V19CHVPublicSchedule.switchEffect, publicSender_rewindEffect,
    publicSender_record, repr_pullback, repr_sum]

/-- The joined-sender construction specializes to the public schedule
on the exact bank coordinates for each preparation. -/
theorem publicSender_effect (terminal : Transcript → Matrix G G ℂ)
    (n : ℕ) (plan : V19CHVPublicSchedule.Plan n) (H : Transcript) (y : Bits (k+n)) :
    (S₀).effect η hp hu k p (fun H => repr (terminal H)) n plan H y =
      repr (V19CHVPublicSchedule.effect P η hp hu terminal n plan H y) := by
  induction n generalizing H with
  | zero => rfl
  | succ n ih =>
    cases plan with
    | none => simp only [Sender.effect_none, V19CHVPublicSchedule.effect_normal, ih, publicSender_rewindEffect]
    | some s =>
      refine Fin.cases ?_ (fun j => ?_) s
      · simp only [Sender.effect_now, V19CHVPublicSchedule.effect_switch_now, ih, publicSender_switchEffect]
      · simp only [Sender.effect_later, V19CHVPublicSchedule.effect_switch_later, ih, publicSender_rewindEffect]

open V19CHVBranchTransport in
theorem publicSender_score (terminal : Transcript → Matrix G G ℂ)
    (n : ℕ) (plan : V19CHVPublicSchedule.Plan n) (H : Transcript) (y : Bits (k+n))
    (J : Matrix G (Fin d) ℂ) (ρ : Operator d) :
    ((S₀).effect η hp hu k p (fun H => repr (terminal H)) n plan H y *
      embed (J.submatrix A id) ρ).trace =
      (V19CHVPublicSchedule.effect P η hp hu terminal n plan H y * embed J ρ).trace := by
  have state : embed (J.submatrix A id) ρ = repr (embed J ρ) := by
    symm
    change ((J * ρ) * Jᴴ).submatrix A A = _
    rw [← Matrix.submatrix_mul_equiv _ _ A (Equiv.refl _) A,
      ← Matrix.submatrix_mul_equiv _ _ A (Equiv.refl _) (Equiv.refl _)]
    rfl
  rw [publicSender_effect, state, ← OwfCommit.V19CHVPaddedRead.represent_mul]
  exact (A).sum_comp (fun i : G =>
    (V19CHVPublicSchedule.effect P η hp hu terminal n plan H y * embed J ρ) i i)

end Public

section Selected

open V19PublicKey V19OperationalPooledCHV V19CHVPrefixExecution V19CHVGlobalPadding
open V19CHVBranchTransport V19CHVPhysicalTarget
open private OwfCommit.V19CHVOutputOracle.Memory OwfCommit.V19CHVOutputOracle.Report from V19CHVOutputOracle
open private OwfCommit.V19CHVIdealStrategy.targetFor from V19CHVIdealStrategy
open private OwfCommit.V19CHVPaperEndpoint.q_pos OwfCommit.V19CHVPaperEndpoint.eta_le from V19CHVPaperEndpoint
open private OwfCommit.V19CHVPaddedRead.coords OwfCommit.V19CHVPaddedRead.represent from V19CHVPaddedRead
open private OwfCommit.V19CHVPhysicalTarget.readout from V19CHVPhysicalTarget

attribute [local instance] nodeFintype
attribute [local irreducible] V19Grid.schedule
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {D : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily D}
  {n : ℕ} {normal : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))

local notation "prep" => V19CHVSourceInput.selectedProgram X c j
local notation "d₀" => X.recorder.circuit.memory
local notation "m₀" => V19SourceExtraction.pivots n (D n)
local notation "q₀" => V19SourceExtraction.labelWidth n (D n)
local notation "Init" => X.recorder.circuit.initial

private abbrev LiveSetup := Pick X × Coord X × OwfCommit.V19CHVOutputOracle.Memory X c

private def liveSetup (path : (prep).Path) : Option (LiveSetup X c) :=
  match (prep).report path with
  | some (pick,some (t,ctrl,memory)) => some (pick,(t,ctrl),memory)
  | _ => none

variable (cut : Fin (V19SourceExtraction.pivots n (D n)+1))
local notation "w₀" => V19Parameters.output n 0 + (m₀-cut.val)
local notation "rows₀" => selectedRows X c j

private def dimensionAt : Option (LiveSetup X c) → ℕ
  | none => d₀
  | some (pick,ctrl,_) => Fintype.card (Global (rows₀ pick) cut.val w₀ 0 ctrl)

private def abortSender (d : ℕ) : Sender d where
  gate _ _ := 1
  read _ b := if b then 0 else 1
  gate_gram _ _ := by simp
  projective _ b := by cases b <;> simp
  complete _ := by simp

private def senderAt : (a : Option (LiveSetup X c)) → Sender (dimensionAt X c j cut a)
  | none => abortSender d₀
  | some (pick,ctrl,_) => publicSender (rows₀ pick) (r := cut.val) (k := w₀) (p := 0) (q := ctrl)

private def injectionAt : (a : Option (LiveSetup X c)) → Matrix (Fin (dimensionAt X c j cut a)) (Fin d₀) ℂ
  | none => (1 : Operator d₀)
  | some (pick,ctrl,_) =>
    (V19CHVRetainedTag.bankInjection (rows₀ pick) (fun _ => 0)).submatrix
      (OwfCommit.V19CHVPaddedRead.coords (rows₀ pick) (r := cut.val) (k := w₀) (p := 0) (q := ctrl)) id

private theorem injectionAt_iso (a : Option (LiveSetup X c)) :
    (injectionAt X c j cut a)ᴴ * injectionAt X c j cut a = 1 := by
  rcases a with _ | ⟨pick,ctrl,memory⟩
  · simp [injectionAt]
  let G := Global (rows₀ pick) cut.val w₀ 0 ctrl
  let A := OwfCommit.V19CHVPaddedRead.coords (rows₀ pick) (r := cut.val) (k := w₀) (p := 0) (q := ctrl)
  let J : Matrix G (Fin d₀) ℂ := V19CHVRetainedTag.bankInjection (rows₀ pick) (fun _ => 0)
  change (Jᴴ).submatrix (Equiv.refl _) A * J.submatrix A (Equiv.refl _) = 1
  rw [Matrix.submatrix_mul_equiv]
  change Jᴴ * J = 1
  ext i j : 1
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (i,fun _ => 0) (Finset.mem_univ _)]
  · simp [Matrix.conjTranspose_apply, J, V19CHVRetainedTag.bankInjection, Matrix.one_apply]
  · intro x _ h
    simp [Matrix.conjTranspose_apply, J, V19CHVRetainedTag.bankInjection, h]

private abbrev dimensions (path : (prep).Path) := dimensionAt X c j cut (liveSetup X c j path)
private abbrev commonLayout : Fin (Fintype.card (Σ path : (prep).Path, Fin (dimensions X c j cut path))) ≃
    Σ path : (prep).Path, Fin (dimensions X c j cut path) := (Fintype.equivFin _).symm

/-- The common binary sender for the actual selected preparation. It
has the same state and row oracles for every original extractor target. -/
def selectedSender := Sender.directSum (commonLayout X c j cut)
  (fun path => senderAt X c j cut (liveSetup X c j path))

def selectedState := prepare (prep) Init (commonLayout X c j cut)
  (fun path => injectionAt X c j cut (liveSetup X c j path)) (fun path => injectionAt_iso X c j cut (liveSetup X c j path))

variable {contexts : ℕ} (context : PMF (Fin contexts))
local notation "Raw" => OwfCommit.V19CHVOutputOracle.Report (contexts := contexts) X

private def terminalAt (i : Fin contexts) (accept : Option Raw → Bool) (H : Transcript) :
    (a : Option (LiveSetup X c)) → Operator (dimensionAt X c j cut a)
  | none => 0
  | some (pick,ctrl,memory) => OwfCommit.V19CHVPaddedRead.represent (rows₀ pick)
    (V19CHVHistoryEffect.terminal (rows₀ pick) (q := ctrl) (fun out =>
      NativeSenderOpening.readEffect
        (OwfCommit.V19CHVPhysicalTarget.readout X c j context i pick memory accept (some ⟨cut,out⟩)) true) H)

variable (θ : ℝ) (pos : 0 < θ) (small : θ ≤ 1/2)
local notation "η" => (θ / q₀)
local notation "hp" => (div_pos pos (OwfCommit.V19CHVPaperEndpoint.q_pos normal))
local notation "hu" => (OwfCommit.V19CHVPaperEndpoint.eta_le θ pos small normal)

private theorem scoreAt (s : Fin (cut.val+1)) (i : Fin contexts) (y : Bits q₀)
    (accept : Option Raw → Bool) (a : Option (LiveSetup X c)) (ρ : Operator d₀) :
    ((senderAt X c j cut a).effect η hp hu w₀ 0 (fun H => terminalAt X c j cut context i accept H a)
      cut.val (V19CHVPublicSchedule.Plan.fromChoice s) [] (OwfCommit.V19CHVIdealStrategy.targetFor cut y) *
      embed (injectionAt X c j cut a) ρ).trace =
      a.elim 0 (fun (pick,ctrl,memory) => eventScore X c j context θ pos small cut s i y pick ctrl memory accept ρ) := by
  rcases a with _ | ⟨pick,ctrl,memory⟩
  · change ((abortSender d₀).effect η hp hu w₀ 0 (fun _ => 0) cut.val (V19CHVPublicSchedule.Plan.fromChoice s) []
      (OwfCommit.V19CHVIdealStrategy.targetFor cut y) * embed _ ρ).trace = 0
    rw [Sender.effect_zero, Matrix.zero_mul, Matrix.trace_zero]
  · exact publicSender_score (rows₀ pick) η hp hu _ cut.val _ [] _ _ ρ

/-- A single normalized padded sender realizes exactly the actual
preparation average for each target, public strategy, and terminal event. -/
theorem selectedScore_eq (s : Fin (cut.val+1)) (i : Fin contexts) (y : Bits q₀) (accept : Option Raw → Bool) :
    ((selectedSender X c j cut).effect η hp hu w₀ 0
      (fun H => join (commonLayout X c j cut) (fun path => terminalAt X c j cut context i accept H (liveSetup X c j path)))
      cut.val (V19CHVPublicSchedule.Plan.fromChoice s) [] (OwfCommit.V19CHVIdealStrategy.targetFor cut y) *
      (selectedState X c j cut).density).trace.re =
    preparedEventScore X c j context θ pos small cut s i y accept := by
  unfold selectedSender selectedState preparedEventScore
  rw [Sender.effect_directSum]
  change (join (commonLayout X c j cut) _ * join (commonLayout X c j cut) _).trace.re = _
  rw [score_join]
  apply congrArg Complex.re
  apply Finset.sum_congr rfl
  intro path _
  rw [scoreAt X c j cut context θ pos small s i y accept]
  unfold liveSetup
  rcases (prep).report path with _ | ⟨pick,_ | ⟨t,ctrl,memory⟩⟩ <;> rfl

/-- Score the actual witness returned at the independently supplied
original target on the single common sender. -/
def selectedWitnessScore (s : Fin (cut.val+1)) (i : Fin contexts) (y : Bits q₀) : ℝ :=
  ((selectedSender X c j cut).effect η hp hu w₀ 0
    (fun H => join (commonLayout X c j cut) (fun path => terminalAt X c j cut context i
      (witnessTest X c j context y) H (liveSetup X c j path)))
    cut.val (V19CHVPublicSchedule.Plan.fromChoice s) [] (OwfCommit.V19CHVIdealStrategy.targetFor cut y) *
    (selectedState X c j cut).density).trace.re

theorem selectedWitnessScore_eq (s : Fin (cut.val+1)) (i : Fin contexts) (y : Bits q₀) :
    selectedWitnessScore X c j cut context θ pos small s i y =
      witnessScore X c j context θ pos small cut s i y :=
  selectedScore_eq X c j cut context θ pos small s i y (witnessTest X c j context y)

theorem selectedUniformScore_eq :
    (∑ s : Fin (cut.val+1), ((PMF.uniformOfFintype (Fin (cut.val+1))) s).toReal *
      ∑ i, (context i).toReal * ∑ y : Bits q₀, ((PMF.uniformOfFintype (Bits q₀)) y).toReal *
        selectedWitnessScore X c j cut context θ pos small s i y) =
      uniformProbabilityAt X c j context θ pos small cut := by
  simp only [uniformProbabilityAt, selectedWitnessScore_eq]

end Selected

end
end OwfCommit.V19CHVSetupBound
