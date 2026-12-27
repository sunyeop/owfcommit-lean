import OwfCommit.Circuits.Control.DeferStep
import OwfCommit.Circuits.GateLists.Gates

/-!
# Exact measurement deferral for a straight-line adaptive circuit

Each measurement writes a fresh classical bit. Subsequent gates can be
enabled by any recorded bit or the result of a NAND circuit over the bank.
The source propagation rule applies projectors to the current state at once.
The target is one unitary word, with all readout postponed to the end.

Only the mathematical description of the output uses a sum over histories.
The compiler traverses the instruction list once and emits at most 66
physical gates per source gate, measurement, or Boolean operation.
-/
namespace OwfCommit.CircuitDefer

open Matrix SimulatorCost
open OpeningControlledGate (Word)
open AdaptiveInstructionLayer (sector)
open CircuitGates (Circuit place)
open RewindCircuit (extend extend_mul extend_adjoint extend_one)
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {q s : ℕ}

abbrev Program (q s : ℕ) := List (Op q s)

def Op.destination : Op q s → Option (Fin s)
  | .gates _ _ => none
  | .save j _ => some j

/-- A static check on wire addresses alone. Guards may read the initial
zero of an unwritten bit, but no result ever overwrites an earlier one. -/
def Valid (A : Program q s) : Prop := (A.filterMap Op.destination).Nodup

def compile (A : Program q s) : Word (q+s+2) := A.flatMap Op.emit

def cost (A : Program q s) : ℕ := (A.map Op.cost).sum

theorem compile_length (A : Program q s) : (compile A).length ≤ 66 * cost A := by
  induction A with
  | nil => simp [compile,cost]
  | cons a A ih =>
    change (a.emit ++ compile A).length ≤ 66 * (a.cost + cost A)
    rw [List.length_append,Nat.mul_add]
    exact Nat.add_le_add a.emit_length ih

/-- A fixed sweep count t can be used throughout a public size class. -/
def circuit (A : Program q s) (t : ℕ) : Circuit (q+s+2) := place t (compile A)

theorem circuit_size (A : Program q s) (t : ℕ) :
    (circuit A t).size ≤ t * (10 * (q+s+2+1)^3) :=
  (circuit A t).size_le

theorem circuit_matrix (A : Program q s) (t : ℕ) (enough : 66 * cost A ≤ t) :
    (circuit A t).matrix = run (compile A) :=
  CircuitGates.place_matrix _ _ ((compile_length A).trans enough)

def blank (s : ℕ) : Bits s := fun _ => false

/-- The unique possible previous record for a given new record. A fresh
destination has value zero before the instruction. -/
def Op.previous (h : Bits s) : Op q s → Bits s
  | .gates _ _ => h
  | .save j _ => Function.update h j false

noncomputable section

def Op.kraus (h : Bits s) : Op q s → Operator (2^q)
  | .gates c w => run (enabled h c w)
  | .save j src => src.effect (Function.update h j false) (h j)

/-- The source circuit makes each measurement at the indicated time. All
off-support histories have zero mass. Deterministic NAND results use the
identity on the consistent branch and zero on the inconsistent branch. -/
def evolve (r : ℕ) (G : Operator (2^q)) (ρ : Operator (2^q*r)) :=
  extend r G * ρ * (extend r G)ᴴ

def step (r : ℕ) (σ : Bits s → Operator (2^q*r)) (a : Op q s) (h : Bits s) :=
  evolve r (a.kraus h) (σ (a.previous h))

def measured (A : Program q s) (r : ℕ) (ρ : Operator (2^q*r)) : Bits s → Operator (2^q*r) :=
  A.foldl (step r) (fun h => if h = blank s then ρ else 0)

abbrev Columns (q s : ℕ) := Bits s → Operator (2^q)

def start (q s : ℕ) : Columns q s := fun h => if h = blank s then 1 else 0

def advance (K : Columns q s) (a : Op q s) (h : Bits s) : Operator (2^q) :=
  a.kraus h * K (a.previous h)

def path (A : Program q s) : Columns q s := A.foldl advance (start q s)

def bundle (K : Columns q s) : RewindCircuit.Rect (2^q) (2^(q+s+2)) :=
  ∑ h, E q h * K h

private theorem sum_pairs {M : Type} [AddCommMonoid M] (j : Fin s) (f : Bits s → M) :
    (∑ h, f h) =
      ∑ p, if p j then 0 else f p + f (Function.update p j true) := by
  let changeBit : Bits s ≃ Bits s := Function.Involutive.toPerm
    (fun p => Function.update p j (!p j)) (by
      intro p
      simp only [Function.update_self,Bool.not_not,Function.update_idem,Function.update_eq_self])
  let top := fun p : Bits s => if p j then f p else 0
  let bottom := fun p : Bits s => if p j then 0 else f p
  calc
    _ = ∑ p, (bottom p + top p) := by
      apply Finset.sum_congr rfl
      intro p _
      cases e : p j <;> simp [top,bottom,e]
    _ = ∑ p, (bottom p + top (changeBit p)) := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,changeBit.sum_comp]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      change bottom p + top (Function.update p j (!p j)) = _
      cases e : p j <;> simp [top,bottom,e]

private def Clear (K : Columns q s) (j : Fin s) : Prop :=
  ∀ p, p j = true → K p = 0

private theorem step_clear (K : Columns q s) (a : Op q s) {j : Fin s}
    (clear : Clear K j) (other : a.destination ≠ some j) : Clear (advance K a) j := by
  intro p hp
  have old : (a.previous p) j = true := by
    cases a with
    | gates _ _ => exact hp
    | save k src =>
      have ne : j ≠ k := fun h => other (congrArg some h.symm)
      simpa only [Op.previous,Function.update_of_ne ne] using hp
  rw [advance,clear _ old,Matrix.mul_zero]

private theorem save_bundle (K : Columns q s) (j : Fin s) (a : Source q s j) (clean : Clear K j) :
    run a.emit * bundle K = bundle (advance K (.save j a)) := by
  rw [bundle,Matrix.mul_sum,bundle,sum_pairs j (fun h => E q h * advance K (.save j a) h)]
  apply Finset.sum_congr rfl
  intro p _
  cases e : p j with
  | true => rw [clean _ e,Matrix.mul_zero,Matrix.mul_zero,ite_eq_left rfl]
  | false =>
    have same : Function.update p j false = p :=
      (congrArg (fun b => Function.update p j b) e.symm).trans (Function.update_eq_self j p)
    rw [← Matrix.mul_assoc,a.on_fresh p e,Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc]
    simp only [advance,Op.kraus,Op.previous,Function.update_self,Function.update_idem,e,
      same,Bool.false_eq_true,ite_false]

private theorem do_bundle (K : Columns q s) (a : Op q s)
    (clean : ∀ j, a.destination = some j → Clear K j) :
    run a.emit * bundle K = bundle (advance K a) := by
  cases a with
  | gates c w =>
    rw [Op.emit,bundle,Matrix.mul_sum,bundle]
    apply Finset.sum_congr rfl
    intro p _
    rw [← Matrix.mul_assoc,switch_on,Matrix.mul_assoc]
    rfl
  | save j src => exact save_bundle K j src (clean j rfl)

private theorem fold_bundle (A : Program q s) (ok : Valid A) (K : Columns q s)
    (clean : ∀ j ∈ A.filterMap Op.destination, Clear K j) :
    run (compile A) * bundle K = bundle (A.foldl advance K) := by
  induction A generalizing K with
  | nil => simp [compile,run]
  | cons a A ih =>
    have prior (j : Fin s) (h : a.destination = some j) : Clear K j :=
      clean j (by simp [h])
    have tail : Valid A := by
      unfold Valid at *
      cases h : a.destination with
      | none => simpa only [List.filterMap_cons,h] using ok
      | some j => exact (List.nodup_cons.mp (by simpa only [List.filterMap_cons,h] using ok)).2
    have fresh (j : Fin s) (h : j ∈ A.filterMap Op.destination) : Clear (advance K a) j := by
      apply step_clear
      · exact clean j (by cases e : a.destination <;> simp [e,h])
      · intro e
        unfold Valid at ok
        simp [e,h] at ok
    change run (a.emit ++ compile A) * bundle K = bundle (A.foldl advance (advance K a))
    rw [run_append,Matrix.mul_assoc,do_bundle K a prior,ih tail _ fresh]

/-- The compiled columns are the coherent direct sum of the branch
operators, including zero-amplitude outcomes and clean scratch. -/
theorem compiled_columns (A : Program q s) (ok : Valid A) :
    run (compile A) * E q (blank s) = bundle (path A) := by
  have init : bundle (start q s) = E q (blank s) := by
    rw [bundle,Finset.sum_eq_single_of_mem (blank s) (Finset.mem_univ _)]
    · simp [start]
    · intro p _ ne
      simp [start,ne]
  rw [← init,path]
  apply fold_bundle _ ok
  intro j _ p set
  have ne : p ≠ blank s := fun h => by rw [h] at set; contradiction
  exact ite_eq_right ne

/-- A single final observation extracts the exact Kraus operator of the
specified history. -/
theorem compiled_path (A : Program q s) (ok : Valid A) (h : Bits s) :
    (E q h)ᴴ * (run (compile A) * E q (blank s)) = path A h := by
  rw [compiled_columns A ok,bundle,Matrix.mul_sum,
    Finset.sum_eq_single_of_mem h (Finset.mem_univ _)]
  · rw [← Matrix.mul_assoc,orthogonal,ite_eq_left rfl,Matrix.one_mul]
  · intro p _ ne
    rw [← Matrix.mul_assoc,orthogonal,ite_eq_right ne.symm,Matrix.zero_mul]

/-- The branch operators form a trace-preserving instrument. -/
theorem complete (A : Program q s) (ok : Valid A) :
    (∑ h, (path A h)ᴴ * path A h) = 1 := by
  let U := run (compile A)
  let Z := E q (blank s)
  have gram : Uᴴ * U = 1 :=
    Unitary.coe_star_mul_self (⟨U,Matrix.mem_unitaryGroup_iff.mpr (run_unitary _)⟩ :
      Matrix.unitaryGroup (Fin (2^(q+s+2))) ℂ)
  have path_eq (h : Bits s) : (path A h)ᴴ = (U * Z)ᴴ * E q h := by
    rw [← compiled_path A ok h,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  calc
    _ = (U * Z)ᴴ * bundle (path A) := by
      rw [bundle,Matrix.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      rw [path_eq,Matrix.mul_assoc]
    _ = 1 := by
      rw [← compiled_columns A ok]
      change (U * Z)ᴴ * (U * Z) = 1
      rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,gram,Matrix.one_mul]
      exact (orthogonal q (blank s) (blank s)).trans (ite_eq_left rfl)

def instrument (A : Program q s) (ok : Valid A) : ClassicalInteraction.Instrument (Bits s) (2^q) where
  rank _ := 1
  kraus h _ := path A h
  complete := by simpa using complete A ok

private theorem fold_measure (A : Program q s) (r : ℕ) (ρ : Operator (2^q*r))
    (K : Columns q s) :
    A.foldl (step r) (fun h => evolve r (K h) ρ) =
      fun h => evolve r (A.foldl advance K h) ρ := by
  induction A generalizing K with
  | nil => rfl
  | cons a A ih =>
    have next : step r (fun h => evolve r (K h) ρ) a =
        fun h => evolve r (advance K a h) ρ := by
      funext h
      simp only [step,evolve,advance,extend_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [List.foldl_cons,List.foldl_cons,next,ih]

open private OwfCommit.RewindCircuit.extend_def from OwfCommit.Simulation.RewindCircuit

theorem measured_path (A : Program q s) (r : ℕ) (ρ : Operator (2^q*r)) (h : Bits s) :
    measured A r ρ h = evolve r (path A h) ρ := by
  have zero : extend r (0 : Operator (2^q)) = 0 := by
    rw [OwfCommit.RewindCircuit.extend_def,map_zero]
  have init : (fun p : Bits s => if p = blank s then ρ else 0) =
      fun p => evolve r (start q s p) ρ := by
    funext p
    by_cases same : p = blank s <;> simp [same,evolve,start,zero]
  rw [measured,init,fold_measure]
  rfl

/-- All s+2 auxiliary qubits start at zero. No intermediate measurement
is made on the right-hand side. -/
def deferred (A : Program q s) (t r : ℕ) (ρ : Operator (2^q*r)) : Operator (2^(q+s+2)*r) :=
  let U := extend r (circuit A t).matrix
  let Z := extend r (E q (blank s))
  U * (Z * ρ * Zᴴ) * Uᴴ

/-- Read the two record coordinates of a density matrix. Equal coordinates
give the subnormalized result of measuring the record and discarding it. -/
def block (q : ℕ) (a b : Bits s) (r : ℕ) (ρ : Operator (2^(q+s+2)*r)) : Operator (2^q*r) :=
  (extend r (E q a))ᴴ * ρ * extend r (E q b)

/-- Off-diagonal histories retain their coherent amplitudes until they
are measured. The reference space has no size or independence condition. -/
theorem deferred_block (A : Program q s) (ok : Valid A) (t : ℕ) (enough : 66 * cost A ≤ t)
    (r : ℕ) (ρ : Operator (2^q*r)) (a b : Bits s) :
    block q a b r (deferred A t r ρ) =
      extend r (path A a) * ρ * (extend r (path A b))ᴴ := by
  rw [block,deferred,circuit_matrix A t enough,← compiled_path A ok a,← compiled_path A ok b]
  simp only [extend_mul,extend_adjoint,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-- Exact measurement deferral for every history. This includes its full
probability, its retained quantum state and all correlations with a reference. -/
theorem deferral (A : Program q s) (ok : Valid A) (t : ℕ) (enough : 66 * cost A ≤ t)
    (r : ℕ) (ρ : Operator (2^q*r)) (h : Bits s) :
    block q h h r (deferred A t r ρ) = measured A r ρ h := by
  rw [deferred_block A ok t enough,measured_path]
  rfl

end
end OwfCommit.CircuitDefer
