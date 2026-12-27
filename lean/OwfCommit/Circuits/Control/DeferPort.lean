import OwfCommit.Circuits.Control.DeferRun
import OwfCommit.Circuits.GateLists.Layer

/-!
# Installing the deferred word in the measured circuit interface

The original memory is the private prefix. The environment is the
complete classical history followed by two clean work wires. The same
bytes are accepted by the fixed-array loader and the native gate parser.
All other environment outcomes have exactly zero Kraus operator.
-/
namespace OwfCommit.CircuitDefer

open Matrix ClassicalInteraction SimulatorCost FiniteGateSet
open AdaptiveInstructionLayer (sector)
open OpeningNativeControl (bits)
open CircuitModel (Port call install physical)
open GateStream (Block encode decode_encode)
open MeasuredGateError (wordUnitary)
open RewindCircuit (extend)
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open private OwfCommit.SharedOpeningProgram.fromBlock from OwfCommit.Model.SharedOpeningProgram
open private OwfCommit.NativeResponseSectors.multiply_insert
  OwfCommit.NativeResponseSectors.insert_mul_entry
  OwfCommit.NativeResponseSectors.insert_mul_outside from OwfCommit.Extraction.NativeResponseSectors
open private OwfCommit.InstrumentDilation.discard_slice
  OwfCommit.InstrumentDilation.extend_sandwich from OwfCommit.Quantum.InstrumentDilation

variable {q s : ℕ}

def packet (A : Program q s) : Block := ⟨q+s+2,compile A,[],[]⟩

theorem packet_size (A : Program q s) : (packet A).size ≤ q+s+2+66*cost A := by
  simp only [packet,Block.size,List.length_nil,Nat.add_zero]
  exact Nat.add_le_add_left (compile_length A) _

private theorem volume (q s : ℕ) : 2^(q+s+2) = 2^q * 2^(s+2) := by
  rw [Nat.add_assoc,pow_add]

def native (A : Program q s) : SharedOpening.Word (2^q) (2^q) :=
  ⟨s+2,⟨fun i => finProdFinEquiv (i,0),
    fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)⟩,volume q s ▸ compile A⟩

noncomputable def port (A : Program q s) := physical (native A)

private theorem fit (A : Program q s) : q ≤ (packet A).qubits := by
  change q ≤ q+s+2
  omega

private theorem from_packet (A : Program q s) :
    OwfCommit.SharedOpeningProgram.fromBlock q (packet A) (fit A) = native A := by
  let W (m : ℕ) (dim : 2^(q+s+2) = 2^q*2^m) : SharedOpening.Word (2^q) (2^q) :=
    ⟨m,⟨fun i => finProdFinEquiv (i,0),
      fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)⟩,dim ▸ compile A⟩
  have eq (m : ℕ) (he : m = s+2) (dim : 2^(q+s+2) = 2^q*2^m) : W m dim = native A := by
    subst m
    rfl
  exact eq (q+s+2-q) (by omega) (by rw [show q+s+2-q = s+2 by omega,volume])

theorem call_packet (A : Program q s) (Q : ℕ) (room : (packet A).size ≤ Q) :
    call Q (2^q) (some (encode (packet A))) = some (port A) := by
  let convert (m : ℕ) (d : 2^m = 2^q) (h : m ≤ (packet A).qubits) :=
    (d ▸ physical (OwfCommit.SharedOpeningProgram.fromBlock m (packet A) h) : Port (2^q))
  have converted (m : ℕ) (eq : m = q) (d : 2^m = 2^q) (h : m ≤ (packet A).qubits) :
      convert m d h = port A := by
    subst m
    unfold convert
    rw [from_packet]
    rfl
  simp only [call,Option.bind_eq_bind,Option.bind_some,decode_encode,Nat.clog_pow _ _ Nat.one_lt_two,
    dite_true,dite_eq_left (fit A),dite_eq_left room,CircuitModel.install_eq]
  exact congrArg some (converted _ (Nat.clog_pow _ _ Nat.one_lt_two) _ _)

/-- The two trailing software-invisible work bits are always zero when
the deferred circuit stops. -/
def record (h : Bits s) : Fin (2^(s+2)) := basis (s+2) (Fin.append h (blank 2))

theorem record_injective (s : ℕ) : Function.Injective (record (s := s)) := by
  intro a b eq
  have same := (basis (s+2)).injective eq
  funext i
  simpa only [Fin.append_left] using congrFun same (Fin.castAdd 2 i)

theorem record_blank (s : ℕ) : record (blank s) = 0 := by
  have e : Fin.append (blank s) (blank 2) = blank (s+2) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; rfl
    · rw [Fin.append_right]; rfl
  rw [record,e]
  exact CircuitBorn.zero_index _

theorem record_bits (h : Bits s) :
    List.ofFn ((basis (s+2)).symm (record h)) = List.ofFn h ++ [false,false] := by
  rw [record,Equiv.symm_apply_apply,List.ofFn_fin_append]
  rfl

private theorem bits_blank (x : Bits q) : bits false x = Fin.append x (blank 2) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact OpeningNativeControl.bits_data _ _ _
  · rw [Fin.append_right]
    simp [bits,blank]

theorem sector_cast (h : Bits s) (i : Fin (2^q)) :
    Fin.cast (volume q s) (sector q h i) = finProdFinEquiv (i,record h) := by
  obtain ⟨x,rfl⟩ := (basis q).surjective i
  apply Fin.ext
  change (sector q h (basis q x)).val = (record h).val + 2^(s+2) * (basis q x).val
  rw [sector_basis,bits_blank,record,CanonicalFlagCoordinates.basis_append_val,
    CanonicalFlagCoordinates.basis_append_val,CanonicalFlagCoordinates.basis_append_val,
    pow_add 2 s 2]
  ring

noncomputable section

def operator (A : Program q s) (j : Fin (2^(s+2))) : Operator (2^q) :=
  MeasuredGateError.kraus (2^q) (2^(s+2)) (port A).columns j

private theorem operator_entry (A : Program q s) (u : Fin (2^(s+2))) (i j : Fin (2^q)) :
    operator A u i j = (run (compile A) * E q (blank s))
      (Fin.cast (volume q s).symm (finProdFinEquiv (i,u))) j := by
  rw [operator,MeasuredGateError.kraus,OwfCommit.InstrumentDilation.discard_slice]
  change (run (native A).gates * ProverResponseLaw.insert (native A).blank) _ _ = _
  rw [OwfCommit.NativeResponseSectors.multiply_insert,OwfCommit.NativeResponseSectors.multiply_insert]
  have transport {a b : ℕ} (eq : a = b) (l : List (Step gates a)) (x : Fin b) (y : Fin a) :
      run (eq ▸ l) x (Fin.cast eq y) = run l (Fin.cast eq.symm x) y := by subst b; rfl
  change run (volume q s ▸ compile A : List (Step gates (2^q * 2^(s+2))))
    (finProdFinEquiv (i,u)) (finProdFinEquiv (j,0)) = _
  rw [← record_blank s,← sector_cast,transport]

/-- Extract any one physical environment outcome. At most one classical
history can correspond to it, even when reports are subsequently merged. -/
theorem operator_sum (A : Program q s) (ok : Valid A) (u : Fin (2^(s+2))) :
    operator A u = ∑ h, if u = record h then path A h else 0 := by
  ext i j : 1
  rw [operator_entry,compiled_columns A ok,bundle,Matrix.sum_apply,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro h _
  by_cases same : u = record h
  · subst u
    rw [← sector_cast,Fin.cast_cast,Fin.cast_refl,ite_eq_left rfl]
    exact OwfCommit.NativeResponseSectors.insert_mul_entry (path A h) (sector q h) i j
  · rw [ite_eq_right same,Matrix.zero_apply]
    apply OwfCommit.NativeResponseSectors.insert_mul_outside
    rintro ⟨k,hk⟩
    have eq := congrArg (Fin.cast (volume q s)) hk
    rw [sector_cast,Fin.cast_cast,Fin.cast_refl] at eq
    exact same (congrArg Prod.snd (finProdFinEquiv.injective eq)).symm

theorem operator_record (A : Program q s) (ok : Valid A) (h : Bits s) :
    operator A (record h) = path A h := by
  simp [operator_sum A ok,(record_injective s).eq_iff]

theorem operator_outside (A : Program q s) (ok : Valid A) (u : Fin (2^(s+2)))
    (bad : u ∉ Set.range record) : operator A u = 0 := by
  have z (h : Bits s) : u ≠ record h := fun same => bad ⟨h,same.symm⟩
  simp [operator_sum A ok,z]

theorem instrument_branch (A : Program q s) (ok : Valid A) (h : Bits s) {r : ℕ}
    (ρ : JointOperator (2^q) r) :
    jointToOperator ((instrument A ok).branch h ρ) = measured A r (jointToOperator ρ) h := by
  rw [measured_path,evolve,OwfCommit.InstrumentDilation.extend_sandwich]
  simp only [instrument,Instrument.branch,Finset.univ_unique,Finset.sum_singleton]
  rfl

/-- Equality at the actual private-memory port, with arbitrary user
report labels and reference system. -/
theorem port_branch {C : Type} (A : Program q s) (ok : Valid A)
    (labels : Fin (2^(s+2)) → Option (Message × C)) (h : Bits s) {r : ℕ}
    (ρ : JointOperator (2^q) r) :
    ((port A).measure labels).instrument.branch (record h) ρ =
      (instrument A ok).branch h ρ := by
  rw [Port.measured_branch]
  change extendReference _ _ (operator A (record h)) * ρ *
    (extendReference _ _ (operator A (record h)))ᴴ = _
  rw [operator_record A ok]
  simp [instrument,Instrument.branch]

theorem port_zero {C : Type} (A : Program q s) (ok : Valid A)
    (labels : Fin (2^(s+2)) → Option (Message × C)) (u : Fin (2^(s+2)))
    (bad : u ∉ Set.range record) {r : ℕ} (ρ : JointOperator (2^q) r) :
    ((port A).measure labels).instrument.branch u ρ = 0 := by
  rw [Port.measured_branch]
  change extendReference _ _ (operator A u) * ρ * (extendReference _ _ (operator A u))ᴴ = _
  rw [operator_outside A ok u bad]
  simp [extendReference]

/-- Any grouping of classical outcomes has the same subnormalized joint
state. It can encode a message, an abort, or private control for a later call. -/
theorem reported {C : Type} (A : Program q s) (ok : Valid A)
    (labels : Fin (2^(s+2)) → Option (Message × C)) (test : Option (Message × C) → Bool)
    {r : ℕ} (ρ : JointOperator (2^q) r) :
    (∑ u : Fin (2^(s+2)), if test (labels u) then
      ((port A).measure labels).instrument.branch u ρ else 0) =
    ∑ h, if test (labels (record h)) then (instrument A ok).branch h ρ else 0 := by
  let f (u : Fin (2^(s+2))) := if test (labels u) then
      ((port A).measure labels).instrument.branch u ρ else 0
  have restrict : (∑ u, f u) = ∑ u ∈ Finset.univ.image (record (s := s)), f u := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro u _ missing
    have bad : u ∉ Set.range record := by
      rintro ⟨h,rfl⟩
      exact missing (Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩)
    simp [f,port_zero A ok labels u bad ρ]
  rw [restrict,Finset.sum_image (record_injective s).injOn]
  simp only [f,port_branch A ok]

end
end OwfCommit.CircuitDefer
