import OwfCommit.Recording.TrialWires.Gate
import OwfCommit.Simulation.Coherent.Column

/-! Assign a block of physical wires to each retained Kraus label.
An all-zero block is the input to the coherent record word. A separate
flag distinguishes that input from a live record with value zero. -/
namespace OwfCommit.TrialWireLayout

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open OpeningControlledGate (Word)
open OpeningNativeControl (encoding)
open InstrumentDilation (blank workspace coordinate embed)
open ProverResponseLaw (insert)
open CoherentSimulationPad (zeros port port_inj port_basis ports)
open TrialWireSwap (Columns side side_inj)
open TrialWireGate (Blank)
open scoped Classical

open private OwfCommit.NPLocalResponse.insert_comp from OwfCommit.Arguments.Provers.LocalResponse

noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} [Fintype X] {p d k : ℕ}

def wires (p k : ℕ) := (List.finRange k).map (Fin.natAdd p)

@[simp] theorem wires_length (p k : ℕ) : (wires p k).length = k := by simp [wires]

theorem wires_nodup (p k : ℕ) : (wires p k).Nodup := by
  apply (List.nodup_finRange k).map
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem blank_test (dim : 2^p = d) (k : ℕ) :
    Blank (port dim (zeros k)) (wires p k) := by
  intro z
  obtain ⟨v,i,rfl⟩ := ports dim z
  have same : (port dim v i) ∈ Set.range (port dim (zeros k)) ↔ v = zeros k := by
    constructor
    · rintro ⟨j,h⟩
      exact (port_inj h).1.symm
    · rintro rfl
      exact Set.mem_range_self i
  rw [same,port_basis,Equiv.symm_apply_apply]
  simp [TrialWireToggle.clean,wires]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

variable (J : Instrument X d) (dim : 2^p = d)
    (tag : (Σ x, Fin (J.rank x)) ↪ Bits k)

def raw (dim : 2^p = d) (tag : (Σ x, Fin (J.rank x)) ↪ Bits k) :
    Fin d × InstrumentDilation.Record J → Fin (2^(p+k+2))
  | (i,none) => encoding false (port dim (zeros k) i)
  | (i,some r) => encoding true (port dim (tag r) i)

theorem raw_inj : Function.Injective (raw J dim tag) := by
  rintro ⟨i,_ | r⟩ ⟨j,_ | t⟩ h
  · have eq := (side_inj.mp h).2
    exact Prod.ext (port_inj eq).2 rfl
  · exact (Bool.false_ne_true (side_inj.mp h).1).elim
  · exact (Bool.false_ne_true (side_inj.mp h).1.symm).elim
  · have eq := port_inj (side_inj.mp h).2
    exact Prod.ext eq.2 (congrArg some (tag.injective eq.1))

def slot : Fin (d*workspace J) ↪ Fin (2^(p+k+2)) :=
  (coordinate J).symm.toEmbedding.trans ⟨raw J dim tag,raw_inj J dim tag⟩

theorem slot_coord (i : Fin d) (r : InstrumentDilation.Record J) :
    slot J dim tag (coordinate J (i,r)) = raw J dim tag (i,r) := by simp [slot]

theorem slot_blank (i : Fin d) :
    slot J dim tag (finProdFinEquiv (i,blank J)) =
      encoding false (port dim (zeros k) i) :=
  slot_coord J dim tag i none

def Recorded (W : Word (p+k)) : Prop :=
  run W * insert (port dim (zeros k)) =
    ∑ x, ∑ a, insert (port dim (tag ⟨x,a⟩)) * J.kraus x a

theorem columns (W : Word (p+k)) (hW : Recorded J dim tag W) :
    Columns J (port dim (zeros k)) (slot J dim tag) W := by
  refine ⟨slot_blank J dim tag, ?_, ?_⟩
  · rw [show run W * insert (port dim (zeros k)) = _ from hW]
    simp only [Matrix.mul_sum,← Matrix.mul_assoc,side,OwfCommit.NPLocalResponse.insert_comp]
    ext i j : 1
    rw [Matrix.mul_apply, ← (coordinate J).sum_comp]
    let term (m : Fin d) (r : InstrumentDilation.Record J) :=
      insert (slot J dim tag) i (coordinate J (m,r)) * embed J (coordinate J (m,r)) j
    change (∑ z : Fin d × InstrumentDilation.Record J, term z.1 z.2) = _
    rw [Fintype.sum_prod_type_right' term,Fintype.sum_option,Fintype.sum_sigma]
    simp only [term,InstrumentDilation.embed_coordinate,mul_zero,Finset.sum_const_zero,
      zero_add,Matrix.sum_apply,Matrix.mul_apply,ProverResponseLaw.insert,slot_coord,raw,
      Function.Embedding.trans_apply]
  · intro j
    obtain ⟨⟨i,r⟩,rfl⟩ := (coordinate J).surjective j
    rw [slot_coord]
    cases r
    · exact ⟨false,_,rfl⟩
    · exact ⟨true,_,rfl⟩

section Word

open CoherentSimulationPad (widen slice pad_injective)
open RoundSchedulePlan (pad)
open VerifierInputLoad (instructions)

variable {C : Type} (A : SharedOpening.Word d d)
    (labels : Fin (2^A.env) → Option (Message × C))

abbrev input := (A.record labels).instrument

def label (fit : A.env ≤ k) :
    (Σ x, Fin ((input A labels).rank x)) ↪ Bits k where
  toFun v := pad k ((basis A.env).symm v.1)
  inj' := by
    rintro ⟨x,i⟩ ⟨y,j⟩ eq
    have h : x = y := (basis A.env).symm.injective (pad_injective fit eq)
    subst y
    have e : i = j := Subsingleton.elim (α := Fin 1) i j
    rw [e]

/-- An actual measured word supplies its own record labels and their
amplitudes. No assumption on the word away from its blank suffix is needed. -/
theorem word_recorded (start : ∀ j, A.blank j = finProdFinEquiv (j,0)) (fit : A.env ≤ k) :
    Recorded (input A labels) dim (label A labels fit) (widen dim A fit) := by
  unfold Recorded
  rw [CoherentSimulationColumn.column dim A start fit]
  apply Finset.sum_congr rfl
  intro x _
  change _ = ∑ _ : Fin 1, insert (port dim (pad k ((basis A.env).symm x))) * slice A x
  rw [Fintype.sum_unique]

theorem word_columns (start : ∀ j, A.blank j = finProdFinEquiv (j,0)) (fit : A.env ≤ k) :
    Columns (input A labels) (port dim (zeros k))
      (slot (input A labels) dim (label A labels fit)) (widen dim A fit) :=
  columns _ _ _ _ (word_recorded dim A labels start fit)

theorem word_budget (fit : A.env ≤ k) :
    TrialWireGate.budget (widen dim A fit) (wires p k) =
      128 * A.gates.length + (2*k + (k+1)^3) := by
  have h := congrArg List.length (CoherentSimulationPad.widened_code dim A fit)
  simp only [instructions,List.length_map] at h
  rw [TrialWireGate.budget,wires_length,h]

end Word
end
end OwfCommit.TrialWireLayout
