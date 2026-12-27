import OwfCommit.Recording.Estimates.InstrumentReflection
import OwfCommit.Trees.NativeRecordingTree

/-! A verified terminal row in the second branch of the stopped sender. -/
namespace OwfCommit.SecondReadout

open TwoPhaseCommitment HonestOpening CompilerTarget Matrix
open scoped Classical ComplexOrder ENNReal InnerProductSpace
noncomputable section

structure Row (A : Schedule) (R : PublicStop.Rule) (n : ℕ)
    (i : Fin (A.copies.count n)) (test : OpeningTest) where
  transcript : Transcript
  transcript_eq : ∀ j, test.transcript j = transcript
  normal : A.normal n = true
  head : CopySetup.Header (A.inputPred n) (A.setup n).keyWidth
  header : (A.setup n).parseHeader (r₁ := A.firstRounds n) (A.copies.readCopy n transcript i) = some head
  second : head.second = true

namespace Row
variable {A : Schedule} {R : PublicStop.Rule} {n : ℕ} {i : Fin (A.copies.count n)}
    {test : OpeningTest} (D : Row A R n i test)

abbrev wire := A.copies.readCopy n D.transcript i
abbrev code := A.tree n (A.copies.pair n i).1 (A.copies.pair n i).2
private abbrev protocol := R.protocol A.copies.protocol
private abbrev labels := A.copies.honestOpening.shareLabels test n

def shareIndex : Fin (labels (A := A) (n := n) (test := test)).length :=
  ⟨(A.copies.pair n i).1.val, by
    rw [HonestOpeningRealization.shareLabels_length]
    change _ < if A.normal n then A.copies.componentsPred n + 1 else 1
    rw [D.normal]
    exact (A.copies.pair n i).1.isLt⟩

def restrictedIndex : Fin (A.copies.honestOpening.shareLabels (R.restrictedTest n test) n).length :=
  D.shareIndex

def share (j : Fin test.dim) : Bool := (labels (A := A) (n := n) (test := test)).get D.shareIndex j

def accepted (j : Fin test.dim) : Bool :=
  (protocol (A := A) (R := R)).verify n D.transcript (test.bit j) (test.witness j)

def pick (b : Bool) (j : Fin test.dim) : Bool := D.accepted j && (D.share j == b)

private theorem share_eq {j : Fin test.dim} (v : Bool)
    (encoded : ((A.copies.decode n D.transcript (test.witness j)).bind fun data =>
          (List.ofFn data.shareVector)[(A.copies.pair n i).1.val]?) = some v) :
    D.share j = v := by
  let reads (k : Fin (if A.copies.normal n then A.copies.componentsPred n+1 else 1))
      (q : Fin test.dim) :=
    ((A.copies.decode n (test.transcript q) (test.witness q)).map
      (fun data => data.shareVector k)).getD false
  let index : Fin (List.ofFn reads).length := D.shareIndex
  change ((List.ofFn reads).get index) j = v
  rw [List.get_ofFn]
  unfold reads
  rw [D.transcript_eq j]
  cases hd : A.copies.decode n D.transcript (test.witness j) with
  | none => simp [hd] at encoded
  | some data =>
    simp only [hd,Option.bind_some] at encoded
    have bound : (A.copies.pair n i).1.val < (if A.copies.normal n then A.copies.componentsPred n+1 else 1) := by
      change (A.copies.pair n i).1.val < (if A.normal n then A.copies.componentsPred n+1 else 1)
      rw [D.normal]
      exact (A.copies.pair n i).1.isLt
    rw [List.getElem?_ofFn, dite_eq_left bound] at encoded
    exact Option.some.inj encoded

/-- A checked terminal witness for the selected copy. This is a local word
from a globally verified opening on the full stopped transcript. -/
structure Checked (b : Bool) (word : Message) where
  key : Message
  digest : Message
  σ : Bits (A.inputPred n+1)
  firstIndex : Bits (A.inputPred n+1)
  secondIndex : Bits (A.inputPred n+1)
  firstMask : Bits (A.inputPred n+1)
  secondMask : Bits (A.inputPred n+1)
  tree : HonestOpening.Tree
  decoded : ((A.setup n).copyCode (code (A := A) (n := n) (i := i))).decode D.wire word =
    some (.branch2 b key σ firstIndex secondIndex firstMask secondMask digest tree)

theorem Checked.first {b : Bool} {word : Message} (O : D.Checked b word) :
    ∃ first, (A.setup n).recordedFirst (code (A := A) (n := n) (i := i)) D.wire = some (O.σ,first) ∧
      (code (A := A) (n := n) (i := i)).firstProof first = FirstTree.ofTree O.tree :=
  ((A.setup n).decoded_branch2 _ O.decoded).1

theorem Checked.same_first_string {b c : Bool} {word other : Message}
    (O : D.Checked b word) (J : D.Checked c other) : O.σ = J.σ := by
  obtain ⟨_,one,_⟩ := O.first
  obtain ⟨_,two,_⟩ := J.first
  exact congrArg Prod.fst (Option.some.inj (one.symm.trans two))

/-- The checked first string is already public in the transcript. -/
def firstString : Option (Bits (A.inputPred n+1)) :=
  ((A.setup n).recordedFirst (code (A := A) (n := n) (i := i)) D.wire).map Prod.fst

theorem Checked.firstString_eq {b : Bool} {word : Message} (O : D.Checked b word) :
    D.firstString = some O.σ := by
  obtain ⟨first,read,_⟩ := O.first
  simp [firstString,read]

/-- Move the verified local word into the recorder's typed selected copy. -/
def Checked.toRecording {M : RecorderArgument.Machines} {ω : Fin M.roots}
    (copy : Fin M.roots → Fin (A.componentsPred n+1) × Fin (A.repetitionsPred n+1))
    (index : Fin M.sites → Fin M.labels → ℕ) (image : Fin M.sites → Message → M.Image)
    (rootIndex : Bits (A.inputPred n+1) ≃ Fin (2^(A.inputPred n+1)))
    (align : copy ω = A.copies.pair n i)
    {b : Bool} {word : Message} (O : D.Checked b word) :
    NativeRecordingTree.Checked (NativeRecordingTree.Family.ofSchedule A n copy index image rootIndex)
      ω D.wire b word where
  key := O.key
  hash := O.digest
  σ := O.σ
  firstIndex := O.firstIndex
  secondIndex := O.secondIndex
  firstMask := O.firstMask
  secondMask := O.secondMask
  tree := O.tree
  verified := by
    change ((A.setup n).copyCode (A.tree n (copy ω).1 (copy ω).2)).decode D.wire word = _
    rw [align]
    exact O.decoded

/-- Extract the selected copy's actual witness from any verified basis
label and identify its bit with the XOR hybrid's selected share. -/
theorem checked_of_accepted {j : Fin test.dim} (ok : D.accepted j = true) :
    ∃ word, A.copies.copyWitness n (test.witness j) i = some word ∧
      Nonempty (D.Checked (D.share j) word) := by
  have valid : (R.protocol A.copies.protocol).verify n D.transcript (test.bit j) (test.witness j) = true := ok
  obtain ⟨word,opened,parsed,decoded,_,share,_⟩ := A.copies.verified_copy_share n D.normal
    D.transcript (test.bit j) (test.witness j) (Bool.and_eq_true_iff.mp valid).2 i
  have bit := D.share_eq opened.bit share
  change ((A.setup n).copyCode (code (A := A) (n := n) (i := i))).decode D.wire word = _ at decoded
  cases opened with
  | branch1 b key seed σ digest mask =>
    obtain ⟨head,_,header,branch,_,_,_,_,_,_⟩ := (A.setup n).decoded_branch1 _ decoded
    have same := Option.some.inj (header.symm.trans D.header)
    rw [same,D.second] at branch
    contradiction
  | branch2 b key σ d₁ d₂ p₁ p₂ digest tree =>
    have same : D.share j = b := bit
    exact ⟨word,parsed,⟨⟨key,digest,σ,d₁,d₂,p₁,p₂,tree,by rw [same]; exact decoded⟩⟩⟩

theorem checked_of_pick {j : Fin test.dim} {b : Bool} (inSector : D.pick b j = true) :
    ∃ word, A.copies.copyWitness n (test.witness j) i = some word ∧ Nonempty (D.Checked b word) := by
  obtain ⟨accepted,share⟩ := Bool.and_eq_true_iff.mp inSector
  have bit : D.share j = b := of_decide_eq_true share
  rw [← bit]
  exact D.checked_of_accepted accepted

def selected (measure : Bool) : Operator test.dim :=
  OpeningHybrid.selectedState (labels (A := A) (n := n) (test := test)) D.shareIndex
    (test.challengeState (protocol (A := A) (R := R)) n false) measure

theorem selected_pos (measure : Bool) : (D.selected measure).PosSemidef :=
  OpeningHybrid.selected_pos _ _ _ (OpeningHybrid.verified_pos _ _ _) _

theorem selected_trace (measure : Bool) :
    (D.selected measure).trace = (test.challengeState (protocol (A := A) (R := R)) n false).trace :=
  OpeningHybrid.selected_trace _ _ _ _

/-- The very opening law of the stopped attacker on this terminal row. -/
def probability (negate measure : Bool) : ℝ :=
  OpeningHybrid.probability (OpeningHybrid.share (R.restrictedTest n test) A.copies.protocol n
    (A.copies.honestOpening.shareLabels (R.restrictedTest n test) n) negate D.restrictedIndex measure)

theorem probability_eq (negate measure : Bool) :
    D.probability negate measure = OpeningHybrid.born (OpeningHybrid.effect test negate) (D.selected measure) := by
  unfold probability
  rw [OpeningHybrid.probability_share,R.challenge_restricted]
  rfl

private theorem selected_zero (a c : Fin test.dim) (legal : (D.accepted a && D.accepted c) = false) :
    D.selected false a c = 0 := by
  have phase_zero {d : ℕ} (bs : List (Fin d → Bool)) (j : ℕ) (ρ : Operator d)
      {a b : Fin d} (zero : ρ a b = 0) : OpeningHybrid.phaseBefore bs j ρ a b = 0 := by
    induction bs generalizing j ρ with
    | nil => exact zero
    | cons bit bs ih =>
      cases j with
      | zero => exact zero
      | succ j => apply ih; simp [XorHybrid.phaseFlip,zero]
  apply phase_zero
  change (if (protocol (A := A) (R := R)).verify n (test.transcript a) (test.bit a) (test.witness a) &&
    (protocol (A := A) (R := R)).verify n (test.transcript c) (test.bit c) (test.witness c) &&
    (!false || (test.bit a == test.bit c)) then test.state a c else 0) = 0
  rw [D.transcript_eq a,D.transcript_eq c]
  change (if (D.accepted a && D.accepted c) && (!false || (test.bit a == test.bit c))
    then test.state a c else 0) = 0
  simp [legal]

private theorem selected_kept :
    EdgeDephasing.selection D.accepted (D.selected false) = D.selected false := by
  ext a c : 1
  cases legal : (D.accepted a && D.accepted c)
  · simp [EdgeDephasing.selection,legal,D.selected_zero a c legal]
  · simp [EdgeDephasing.selection,legal]

theorem selected_measured :
    D.selected true = ∑ b : Bool, EdgeDephasing.selection (D.pick b) (D.selected false) := by
  change XorHybrid.dephase (D.share) (D.selected false) = _
  rw [EdgeDephasing.dephase_eq_sum_selection]
  apply Finset.sum_congr rfl
  intro b _
  ext a c : 1
  cases legal : (D.accepted a && D.accepted c)
  · simp [EdgeDephasing.selection,D.selected_zero a c legal]
  · obtain ⟨ha,hc⟩ := Bool.and_eq_true_iff.mp legal
    simp [EdgeDephasing.selection,pick,ha,hc]

section Physical

variable (G : PhysicalReadout.Dilation test.dim)

abbrev space := test.dim * G.workspace

def system (j : Fin (space G)) : Fin test.dim := (finProdFinEquiv.symm j).1

/-- The first challenge projects only to verification and the selected
share. It does not measure a basis coordinate or reveal its witness. -/
def sector (b : Bool) : Operator (space G) :=
  EdgeDephasing.selectionProjector (D.pick b ∘ system G)

abbrev reflection : Operator (space G) := PhysicalReadout.reflect G

/-- After measuring the share, reflect and perform the opposite-sector
verification before making any terminal witness measurement. -/
def transitionGate (b : Bool) : Operator (space G) :=
  D.sector G (!b) * reflection G * D.sector G b

def prepared : Operator (space G) := G.prepare (D.selected false)

def output (b : Bool) : Operator (space G) :=
  D.transitionGate G b * D.prepared G * (D.transitionGate G b)ᴴ

theorem output_pos (b : Bool) : (D.output G b).PosSemidef :=
  (G.prepare_pos (D.selected_pos false)).mul_mul_conjTranspose_same _

def coordinateMass (b : Bool) (j : Fin (space G)) : ℝ := (D.output G b j j).re

theorem coordinate_nonneg (b : Bool) (j : Fin (space G)) : 0 ≤ D.coordinateMass G b j :=
  (Complex.nonneg_iff.mp ((D.output_pos G b).diag_nonneg (i := j))).1

def transitionMass : ℝ := ∑ b : Bool, (D.output G b).trace.re

theorem coordinate_sum :
    (∑ b : Bool, ∑ j : Fin (space G), D.coordinateMass G b j) = D.transitionMass G := by
  simp only [coordinateMass,transitionMass,Matrix.trace,Matrix.diag,Complex.re_sum]

theorem coordinate_verified {b : Bool} {j : Fin (space G)}
    (positive : 0 < D.coordinateMass G b j) : D.pick (!b) (system G j) = true := by
  by_contra! no
  have zero : D.pick (!b) (system G j) = false := Bool.eq_false_iff.mpr no
  have vanish (k : Fin (space G)) : D.transitionGate G b j k = 0 := by
    rw [transitionGate,Matrix.mul_assoc]
    change (Matrix.diagonal (fun q : Fin (space G) =>
      if D.pick (!b) (system G q) then (1 : ℂ) else 0) * (reflection G * D.sector G b)) j k = 0
    rw [Matrix.diagonal_mul]
    simp [zero]
  have entry (k : Fin (space G)) : (D.transitionGate G b * D.prepared G) j k = 0 := by
    simp [Matrix.mul_apply,vanish]
  have diagonal : D.output G b j j = 0 := by
    unfold output
    rw [Matrix.mul_apply]
    simp only [entry,zero_mul,Finset.sum_const_zero]
  simp [coordinateMass,diagonal] at positive

theorem initial_sector_nonempty {b : Bool} {j : Fin (space G)}
    (positive : 0 < D.coordinateMass G b j) : ∃ q, D.pick b q = true := by
  by_contra! absent
  have zero : ∀ q, D.pick b q = false := fun q => Bool.eq_false_iff.mpr (absent q)
  have empty : D.sector G b = 0 := by
    simp [sector,EdgeDephasing.selectionProjector,zero]
  simp [coordinateMass,output,transitionGate,empty] at positive

/-- A positive measured witness is verified. Its opposite opening is a
support implication of the first projection, with no initial witness read. -/
theorem positive_coordinate {b : Bool} {j : Fin (space G)}
    (positive : 0 < D.coordinateMass G b j) :
    ∃ (measured initial : Message) (O : D.Checked (!b) measured) (I : D.Checked b initial),
      A.copies.copyWitness n (test.witness (system G j)) i = some measured ∧ O.σ = I.σ := by
  obtain ⟨measured,exactWord,⟨O⟩⟩ := D.checked_of_pick (D.coordinate_verified G positive)
  obtain ⟨q,origin⟩ := D.initial_sector_nonempty G positive
  obtain ⟨initial,_,⟨I⟩⟩ := D.checked_of_pick origin
  exact ⟨measured,initial,O,I,exactWord,Checked.same_first_string D O I⟩

private abbrev accept := G.acceptSpace (space G)
private def original (j : Fin (space G * space G)) : Fin test.dim :=
  system G (PhysicalReadout.system j)
private abbrev ψ := RewindCircuit.purify (D.prepared G) (G.prepare_pos (D.selected_pos false))

private def part (p : Fin test.dim → Bool) : OpeningSpace (space G * space G) :=
  RewindCircuit.clm (RewindCircuit.extend (space G) (EdgeDephasing.selectionProjector (p ∘ system G))) (ψ D G)

private theorem part_entry (p : Fin test.dim → Bool) (j : Fin (space G * space G)) :
    part D G p j = if p (original G j) then ψ D G j else 0 := by
  unfold part
  rw [PhysicalReadout.lifted_select,PhysicalReadout.select_clm]
  rfl

private def basisLabel (j : Fin (space G * space G)) : Option (Bool × Unit) :=
  if D.accepted (original G j) then some (D.share (original G j),()) else none

private theorem sector_label (b : Bool) (j : Fin (space G * space G)) :
    (basisLabel D G j).any (fun x => x.1 == b) = D.pick b (original G j) := by
  by_cases valid : D.accepted (original G j) = true <;> simp [basisLabel,pick,valid]

private def history : ReflectedHistory :=
  CompilerReadout.history (basisLabel D G) (accept G) (ψ D G)

private theorem state_eq (b : Bool) : (history D G).state b = part D G (D.pick b) := by
  apply (WithLp.equiv 2 (Fin (space G * space G) → ℂ)).injective
  funext j
  change (if (basisLabel D G j).any (fun z => z.1 == b) then ψ D G j else 0) = part D G (D.pick b) j
  rw [part_entry,sector_label]

private theorem part_add :
    part D G (D.pick false) + part D G (D.pick true) = part D G D.accepted := by
  apply (WithLp.equiv 2 (Fin (space G * space G) → ℂ)).injective
  funext j
  change part D G (D.pick false) j + part D G (D.pick true) j = part D G D.accepted j
  simp only [part_entry]
  have split (ok b : Bool) (z : ℂ) :
      (if ok && (b == false) then z else 0) + (if ok && (b == true) then z else 0) =
        if ok then z else 0 := by cases ok <;> cases b <;> simp
  exact split _ _ _

private theorem acceptance_part (negate : Bool)
    (compression : G.initᴴ * G.accept * G.init = OpeningHybrid.effect test negate) (p : Fin test.dim → Bool) :
    ‖(accept G).starProjection (part D G p)‖^2 =
      OpeningHybrid.born (OpeningHybrid.effect test negate) (EdgeDephasing.selection p (D.selected false)) := by
  let Q := EdgeDephasing.selectionProjector (p ∘ system G)
  rw [G.accept_projector]
  change ‖RewindCircuit.clm (RewindCircuit.extend (space G) G.accept)
    (RewindCircuit.clm (RewindCircuit.extend (space G) Q) (ψ D G))‖^2 = _
  rw [← ContinuousLinearMap.comp_apply, ← RewindCircuit.clm_mul, ← RewindCircuit.extend_mul]
  refine (RewindCircuit.norm_purified_action (G.accept * Q) _ _).trans ?_
  have arrange : (G.accept * Q) * D.prepared G * (G.accept * Q)ᴴ =
      G.accept * (Q * D.prepared G * Qᴴ) * G.acceptᴴ := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have selection : Q * D.prepared G * Qᴴ = G.prepare (EdgeDephasing.selection p (D.selected false)) :=
    G.select_prepare p _
  rw [arrange,selection,G.accept_trace,compression]
  rfl

private theorem acceptance (negate measure : Bool)
    (compression : G.initᴴ * G.accept * G.init = OpeningHybrid.effect test negate) :
    ReflectedScore.acceptance (history D G) measure = D.probability negate measure := by
  let s (b : Bool) : OpeningSpace (space G * space G) := (history D G).state b
  rw [D.probability_eq]
  cases measure
  · change ‖(accept G).starProjection (s false + s true)‖^2 = _
    rw [show s false = _ from state_eq D G false,show s true = _ from state_eq D G true,part_add,
      acceptance_part D G negate compression,D.selected_kept]
  · change ‖(accept G).starProjection (s false)‖^2 + ‖(accept G).starProjection (s true)‖^2 = _
    rw [show s false = _ from state_eq D G false,show s true = _ from state_eq D G true,
      acceptance_part D G negate compression,acceptance_part D G negate compression,D.selected_measured,Fintype.sum_bool]
    simp only [OpeningHybrid.born,Matrix.mul_add,Matrix.trace_add,Complex.add_re]
    exact add_comm _ _

def verifiedMass : ℝ := (test.challengeState (protocol (A := A) (R := R)) n false).trace.re

theorem verifiedMass_nonneg : 0 ≤ verifiedMass (A := A) (R := R) (n := n) (test := test) :=
  (Complex.nonneg_iff.mp (OpeningHybrid.verified_pos test (R.protocol A.copies.protocol) n).trace_nonneg).1

theorem verifiedMass_le_one : verifiedMass (A := A) (R := R) (n := n) (test := test) ≤ 1 :=
  OpeningHybrid.verified_trace test (R.protocol A.copies.protocol) n

private theorem alpha : (history D G).alpha = verifiedMass (A := A) (R := R) (n := n) (test := test) := by
  have mass (b : Bool) : ‖(history D G).state b‖^2 =
      (EdgeDephasing.selection (D.pick b) (D.selected false)).trace.re := by
    have eq := congrArg (fun v : OpeningSpace (space G * space G) => ‖v‖^2) (state_eq D G b)
    refine eq.trans ?_
    let Q := EdgeDephasing.selectionProjector (D.pick b ∘ system G)
    have arranged : Q * D.prepared G * Qᴴ =
        G.prepare (EdgeDephasing.selection (D.pick b) (D.selected false)) := G.select_prepare _ _
    refine (RewindCircuit.norm_purified_action Q _ _).trans ?_
    rw [arranged,G.prepare_trace]
  rw [ReflectedHistory.alpha,mass false,mass true,← Complex.add_re,← trace_add]
  have dephase := D.selected_measured
  rw [Fintype.sum_bool] at dephase
  rw [add_comm,← dephase,D.selected_trace]
  rfl

private theorem opposite_eq (b : Bool) :
    (history D G).opposite b =
      RewindCircuit.clm (RewindCircuit.extend (space G) (D.transitionGate G b)) (ψ D G) := by
  have valid : (history D G).valid (!b) =
      ControlledOpening.Circuit.coordinateSupport (D.pick (!b) ∘ original G) := by
    change ControlledOpening.Circuit.coordinateSupport _ = _
    congr 1
    exact funext (sector_label D G (!b))
  have same (U V : Submodule ℂ (OpeningSpace (space G * space G))) (equal : U = V)
      (v : OpeningSpace (space G * space G)) : U.starProjection v = V.starProjection v := by subst V; rfl
  unfold ReflectedHistory.opposite
  refine (same _ _ valid _).trans ?_
  change (ControlledOpening.Circuit.coordinateSupport (D.pick (!b) ∘ original G)).starProjection
    (-(G.acceptSpace (space G)).reflection ((history D G).state b)) = _
  rw [show (history D G).state b = _ from state_eq D G b, PhysicalReadout.coord_projection,
    PhysicalReadout.reflect_apply,part]
  have choice : EdgeDephasing.selectionProjector (D.pick (!b) ∘ original G) =
      RewindCircuit.extend (space G) (D.sector G (!b)) :=
    (PhysicalReadout.lifted_select (D.pick (!b) ∘ system G)).symm
  change RewindCircuit.clm (EdgeDephasing.selectionProjector (D.pick (!b) ∘ original G))
    (RewindCircuit.clm (RewindCircuit.extend (space G) (reflection G)) (part D G (D.pick b))) = _
  rw [choice]
  simp only [part,transitionGate,sector,RewindCircuit.extend_mul,RewindCircuit.clm_mul,ContinuousLinearMap.comp_apply]

private theorem transition : (history D G).transition = D.transitionMass G := by
  have weight (b : Bool) : ‖(history D G).opposite b‖^2 = (D.output G b).trace.re :=
    (congrArg (fun v : OpeningSpace (space G * space G) => ‖v‖^2) (opposite_eq D G b)).trans
      (RewindCircuit.norm_purified_action _ _ _)
  rw [ReflectedHistory.transition,transitionMass,Fintype.sum_bool,weight false,weight true,add_comm]

theorem transition_le_one : D.transitionMass G ≤ 1 := by
  rw [← transition D G]
  exact (history D G).transition_le_alpha.trans
    (by rw [alpha D G]; exact OpeningHybrid.verified_trace _ _ _)

theorem squared_gap_le_transition (negate : Bool)
    (compression : G.initᴴ * G.accept * G.init = OpeningHybrid.effect test negate) :
    4 * (D.probability negate false - D.probability negate true)^2 ≤
      verifiedMass (A := A) (R := R) (n := n) (test := test) * D.transitionMass G := by
  let H := history D G
  rw [← acceptance D G negate false compression,← acceptance D G negate true compression,
    ReflectedScore.difference,← alpha D G,← transition D G]
  have square := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * |H.gap|) H.bound 2
  rw [Real.sq_sqrt (mul_nonneg H.alpha_nonneg H.transition_nonneg),mul_pow,sq_abs] at square
  norm_num at square
  exact square

/-- After the two sector checks, measure the surviving witness coordinate.
The first component is the earlier share-bit outcome. All unretained mass
is sent to failure. No basis read takes place before reflection. -/
def response : PMF (Option (Bool × Fin (space G))) :=
  PMF.ofFintype (fun
    | none => ENNReal.ofReal (1 - D.transitionMass G)
    | some (b,j) => ENNReal.ofReal (D.coordinateMass G b j)) (by
      rw [Fintype.sum_option,Fintype.sum_prod_type]
      simp only
      simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => D.coordinate_nonneg G _ j)]
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun b _ => Finset.sum_nonneg fun j _ => D.coordinate_nonneg G b j),
        D.coordinate_sum,← ENNReal.ofReal_add (sub_nonneg.mpr (D.transition_le_one G))
          (by rw [← D.coordinate_sum]; exact Finset.sum_nonneg fun b _ =>
            Finset.sum_nonneg fun j _ => D.coordinate_nonneg G b j),
        sub_add_cancel,ENNReal.ofReal_one])

@[simp] theorem response_some (b : Bool) (j : Fin (space G)) :
    D.response G (some (b,j)) = ENNReal.ofReal (D.coordinateMass G b j) :=
  PMF.ofFintype_apply _ _

theorem response_support {b : Bool} {j : Fin (space G)}
    (positive : some (b,j) ∈ (D.response G).support) : 0 < D.coordinateMass G b j := by
  have nonzero := (PMF.mem_support_iff _ _).mp positive
  rw [D.response_some] at nonzero
  exact lt_of_le_of_ne (D.coordinate_nonneg G b j) fun zero => by
    apply nonzero
    rw [← zero,ENNReal.ofReal_zero]

theorem response_success :
    (((D.response G).map Option.isSome) true).toReal = D.transitionMass G := by
  rw [PMF.map_apply,tsum_fintype,Fintype.sum_option,Fintype.sum_prod_type]
  simp only [Option.isSome_none,Bool.true_eq_false,ite_false,Option.isSome_some,ite_true,zero_add]
  simp_rw [D.response_some,← ENNReal.ofReal_sum_of_nonneg (fun j _ => D.coordinate_nonneg G _ j)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => Finset.sum_nonneg fun j _ => D.coordinate_nonneg G b j),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun j _ => D.coordinate_nonneg G b j),
    D.coordinate_sum]

/-- Both basis labels pass the public verifier on the same stopped
transcript. Their selected shares are opposite, as read by the XOR hybrid. -/
theorem positive_full_openings {b : Bool} {j : Fin (space G)}
    (positive : some (b,j) ∈ (D.response G).support) :
    ∃ q : Fin test.dim,
      D.accepted q = true ∧ D.share q = b ∧
      D.accepted (system G j) = true ∧ D.share (system G j) = !b := by
  have mass := D.response_support G positive
  obtain ⟨q,prior⟩ := D.initial_sector_nonempty G mass
  have observed := D.coordinate_verified G mass
  obtain ⟨priorOk,priorBit⟩ := Bool.and_eq_true_iff.mp prior
  obtain ⟨readOk,readBit⟩ := Bool.and_eq_true_iff.mp observed
  exact ⟨q,priorOk,of_decide_eq_true priorBit,readOk,of_decide_eq_true readBit⟩

/-- A successful measurement supplies the observed word, the public first
string, and the unmeasured opposite-bit support needed by the recorder. -/
theorem response_checked {b : Bool} {j : Fin (space G)}
    (positive : some (b,j) ∈ (D.response G).support) :
    ∃ (measured initial : Message) (O : D.Checked (!b) measured) (I : D.Checked b initial),
      A.copies.copyWitness n (test.witness (system G j)) i = some measured ∧
      D.firstString = some O.σ ∧ O.σ = I.σ := by
  obtain ⟨measured,initial,O,I,read,σ⟩ := D.positive_coordinate G (D.response_support G positive)
  exact ⟨measured,initial,O,I,read,Checked.firstString_eq D O,σ⟩

end Physical

end Row

section Terminal
open NativeSenderOpening
variable (A : Schedule) (R : PublicStop.Rule) (C : Circuit)
  (n : ℕ) (i : Fin (A.copies.count n))
private abbrev stopped := R.protocol A.copies.protocol

/-- Select the actual branch-two transcript of a reached sender position. -/
def parse (p : Position C (stopped A R) n) : Option (Row A R n i (localTest C (stopped A R) n p)) :=
  if normal : A.normal n = true then
    match found : (A.setup n).parseHeader (r₁ := A.firstRounds n) (A.copies.readCopy n p.transcript i) with
    | none => none
    | some head =>
      if second : head.second = true then some ⟨p.transcript,fun _ => rfl,normal,head,found,second⟩
      else none
  else none

end Terminal

end
end OwfCommit.SecondReadout
