import OwfCommit.Circuits.AdaptiveControl.AdaptivePathLayout
import OwfCommit.Protocol.Traffic.CanonicalFlagCoordinates

/-! An initialized dilation for an adaptive measured path tree. The first
environment bit records the selected branch. The remaining bits use a
supplied injective path code. The unitary completion is algebraic. -/
namespace OwfCommit.AdaptivePathDilation

open ClassicalInteraction Matrix RewindCircuit KrausEquality AdaptivePath
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open private OwfCommit.SZKPhaseLayout.binary_zero from OwfCommit.Simulation.Implementation.PhaseLayout
open private OwfCommit.MatchedKrausError.gram OwfCommit.MatchedKrausError.entry from OwfCommit.Simulation.MatchedKrausError
open private OwfCommit.InstrumentDilation.unitary_extension from OwfCommit.Quantum.InstrumentDilation
open private OwfCommit.InstrumentDilation.discard_slice from OwfCommit.Quantum.InstrumentDilation
open private OwfCommit.RewindCircuit.projector from OwfCommit.Simulation.RewindCircuit

variable {d : ℕ} (T : Tree Bool d)

/-- A caller can budget the register width independently of the maximum
width of the branches in the abstract tree. -/
structure Layout where
  bits : ℕ
  address : T.Path ↪ Fin (2^bits)

def Layout.canonical : Layout T := ⟨T.bits,T.address⟩

variable (L : Layout T)

abbrev workspace := 2^(L.bits+1)

/-- Prepend the terminal outcome to the path's original binary address. -/
def tagged (b : Bool) (i : Fin (2^L.bits)) : Fin (workspace T L) :=
  PermutationDecoder.binary (L.bits+1) (Fin.cons b ((PermutationDecoder.binary L.bits).symm i))

def flag (i : Fin (workspace T L)) : Bool := (PermutationDecoder.binary (L.bits+1)).symm i 0

@[simp] theorem flag_tagged (b : Bool) (i : Fin (2^L.bits)) : flag T L (tagged T L b i) = b := by
  simp [flag,tagged]

@[simp] theorem flag_zero : flag T L 0 = false := by
  rw [← OwfCommit.SZKPhaseLayout.binary_zero (L.bits+1)]
  simp [flag]

def matchFlag (j : Fin (d*workspace T L)) : Bool := flag T L (finProdFinEquiv.symm j).2

/-- The logical match predicate is the first environment bit in the actual
canonical padded register, after the private register and phase ancillas. -/
theorem physical_matchFlag {p : ℕ} (fit : d ≤ 2^p) (j : Fin (d*workspace T L)) :
    (CanonicalFlagCoordinates.basis (p+(L.bits+1)+2)).symm (CanonicalFlagCoordinates.address fit j)
      (CanonicalFlagCoordinates.workBit p (L.bits+1) 0) = matchFlag T L j :=
  CanonicalFlagCoordinates.workBit_eq fit j 0

def pathAddress : T.Path ↪ Fin (workspace T L) where
  toFun p := tagged T L (T.outcome p) (L.address p)
  inj' p q same := by
    have eq := (PermutationDecoder.binary (L.bits+1)).injective same
    have tail := congrArg (fun x : Bits (L.bits+1) => PermutationDecoder.binary L.bits (Fin.tail x)) eq
    exact L.address.injective (by simpa only [Fin.tail_cons,Equiv.apply_symm_apply] using tail)

@[simp] theorem pathAddress_flag (p : T.Path) : flag T L (pathAddress T L p) = T.outcome p := flag_tagged ..

@[simp] theorem pathAddress_tail (p : T.Path) :
    PermutationDecoder.binary L.bits
      (Fin.tail ((PermutationDecoder.binary (L.bits+1)).symm (pathAddress T L p))) = L.address p := by
  simp [pathAddress,tagged]

def fullKraus : Fin (workspace T L) → Operator d := Tree.padded (pathAddress T L) T.product

def branchKraus (b : Bool) : Fin (workspace T L) → Operator d :=
  Tree.padded (pathAddress T L) (T.selected b)

theorem branchKraus_flag (b : Bool) (i : Fin (workspace T L)) :
    branchKraus T L b i = if flag T L i = b then fullKraus T L i else 0 := by
  by_cases hit : ∃ p : T.Path, pathAddress T L p = i
  · rcases hit with ⟨p,rfl⟩
    rw [branchKraus,fullKraus,Tree.padded_at,Tree.padded_at,pathAddress_flag,Tree.selected]
    by_cases eq : T.outcome p = b <;> simp [eq]
  · simp [branchKraus,fullKraus,Tree.padded,hit]

/-- The complete initialized columns. Unused environment rows are zero. -/
def columns : Rect d (d*workspace T L) := MatchedKrausError.columns (fullKraus T L)

def successColumns : Rect d (d*workspace T L) := MatchedKrausError.columns (branchKraus T L true)

def matchProjector : Operator (d*workspace T L) := OwfCommit.RewindCircuit.projector (matchFlag T L)

theorem projected_columns : matchProjector T L * columns T L = successColumns T L := by
  ext j k : 1
  obtain ⟨⟨a,i⟩,rfl⟩ := (finProdFinEquiv : Fin d × Fin (workspace T L) ≃ _).surjective j
  rw [matchProjector,OwfCommit.RewindCircuit.projector,Matrix.diagonal_mul]
  simp only [columns,successColumns,MatchedKrausError.columns,Equiv.symm_apply_apply,matchFlag]
  rw [branchKraus_flag]
  cases flag T L i <;> simp

/-- On the same workspace and coordinate layout, any forward columns give
these successful Kraus columns when the flag is checked and the workspace
is discarded. This identity has no normalization hypothesis on `F`. -/
theorem projected_difference (F : Rect d (d*workspace T L)) :
    MatchedKrausError.columns
      (MeasuredGateError.kraus d (workspace T L) (matchProjector T L * F)) -
      successColumns T L = matchProjector T L * (F-columns T L) := by
  let K := MeasuredGateError.kraus d (workspace T L) (matchProjector T L * F)
  have reconstruct : MatchedKrausError.columns K = matchProjector T L * F := by
    ext j k : 1
    let E : Fin d × Fin (workspace T L) ≃ Fin (d*workspace T L) := finProdFinEquiv
    obtain ⟨⟨a,i⟩,rfl⟩ := E.surjective j
    change K (E.symm (E (a,i))).2 (E.symm (E (a,i))).1 k = _
    rw [Equiv.symm_apply_apply]
    exact OwfCommit.InstrumentDilation.discard_slice i (matchProjector T L * F) a k
  change MatchedKrausError.columns K - successColumns T L = _
  rw [reconstruct,← projected_columns,Matrix.mul_sub]

variable (I : Instrument Bool d)

/-- The path tree describes both unnormalized branches of the native
instrument on every private input at a one-dimensional reference. -/
def Represents : Prop := ∀ b (ρ : JointOperator d 1), I.branch b ρ = T.apply b ρ

variable (same : Represents T I)
include same

theorem private_branch (b : Bool) (σ : Operator d) :
    privateAction (branchKraus T L b) σ = privateAction (I.kraus b) σ := by
  rw [branchKraus,Tree.padded_action,← T.private_eq b (same b)]

private theorem branch_gram (b : Bool) :
    (∑ i, (branchKraus T L b i)ᴴ * branchKraus T L b i) = ∑ j, (I.kraus b j)ᴴ * I.kraus b j := by
  rw [← OwfCommit.MatchedKrausError.gram,← OwfCommit.MatchedKrausError.gram]
  ext i j : 1
  rw [OwfCommit.MatchedKrausError.entry,OwfCommit.MatchedKrausError.entry,private_branch T L I same]

/-- Both branches are needed for the normalized isometry. Native Kraus
completeness therefore certifies every initialized column. -/
theorem columns_isometry : (columns T L)ᴴ * columns T L = 1 := by
  have row (i : Fin (workspace T L)) : (fullKraus T L i)ᴴ * fullKraus T L i =
      (branchKraus T L true i)ᴴ * branchKraus T L true i + (branchKraus T L false i)ᴴ * branchKraus T L false i := by
    rw [branchKraus_flag,branchKraus_flag]
    cases flag T L i <;> simp
  rw [columns,OwfCommit.MatchedKrausError.gram]
  simp_rw [row]
  rw [Finset.sum_add_distrib,branch_gram T L I same false,branch_gram T L I same true]
  simpa only [Fintype.sum_bool] using I.complete

private def completion : Matrix.unitaryGroup (Fin (d*workspace T L)) ℂ :=
  (OwfCommit.InstrumentDilation.unitary_extension 0 (columns T L) (columns_isometry T L I same)).choose

/-- Ideal rewind circuit. A dense unitary completion determines the prescribed
columns from the all-zero workspace. -/
def circuit : Circuit d where
  workspace := workspace T L
  zero := 0
  dilation := completion T L I same
  matchFlag := matchFlag T L
  finish := OutputChannel.discard d (workspace T L)

@[simp] theorem circuit_workspace : (circuit T L I same).workspace = 2^(L.bits+1) := rfl

@[simp] theorem circuit_zero : (circuit T L I same).zero = (0 : Fin (workspace T L)) := rfl

@[simp] theorem circuit_zero_bits :
    (PermutationDecoder.binary (L.bits+1)).symm (circuit T L I same).zero = (fun _ => false) := by
  rw [circuit_zero,← OwfCommit.SZKPhaseLayout.binary_zero (L.bits+1),Equiv.symm_apply_apply]

@[simp] theorem circuit_flag (j : Fin (d*workspace T L)) : (circuit T L I same).matchFlag j = matchFlag T L j := rfl

theorem forward_eq : (circuit T L I same).forward = columns T L :=
  (OwfCommit.InstrumentDilation.unitary_extension 0 (columns T L) (columns_isometry T L I same)).choose_spec

theorem projected_forward_eq : (circuit T L I same).M * (circuit T L I same).forward = successColumns T L := by
  rw [forward_eq]
  exact projected_columns T L

theorem matchedKraus_eq (i : Fin (circuit T L I same).finish.rank) :
    matchedKraus (circuit T L I same) i = branchKraus T L true i := by
  rw [matchedKraus,projected_forward_eq]
  exact MatchedKrausError.slice _ _

/-- The success branch of the ideal circuit is the native branch on every
joint input, including inputs entangled with an arbitrary reference. -/
theorem matchedOutput_eq {r : ℕ} (ρ : JointOperator d r) :
    (circuit T L I same).matchedOutput (jointToOperator ρ) = jointToOperator (I.branch true ρ) := by
  apply matchedOutput_eq_branch_of_matrixUnits
  intro i j
  have family : matchedKraus (circuit T L I same) = branchKraus T L true := funext (matchedKraus_eq T L I same)
  rw [family]
  exact private_branch T L I same true _

/-- Measuring the flag and discarding the padded register produces both
native branches with the same retained private memory. -/
def instrument : Instrument Bool d where
  rank _ := workspace T L
  kraus := branchKraus T L
  complete := by
    rw [Fintype.sum_bool,branch_gram T L I same false,branch_gram T L I same true]
    simpa only [Fintype.sum_bool] using I.complete

theorem instrument_branch {r : ℕ} (b : Bool) (ρ : JointOperator d r) :
    (instrument T L I same).branch b ρ = I.branch b ρ :=
  reference_eq_of_matrixUnits (branchKraus T L b) (I.kraus b)
    (fun i j => private_branch T L I same b (Matrix.single i j 1)) ρ

end
end OwfCommit.AdaptivePathDilation
