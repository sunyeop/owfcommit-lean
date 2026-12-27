import OwfCommit.Circuits.Gates.GateStreamPaddingObservation
import OwfCommit.Circuits.Realization.NativeGateValidation

/-! Restriction to restored controller registers and measurement of the
original environment give the native Kraus branches. A spectator and an
arbitrary outside reference may both be entangled with the data. -/
namespace OwfCommit.NativeCallObservation

open ClassicalInteraction Matrix ProverInstruments SimulatorCost FiniteGateSet
open GateStream GateStreamPadding GateStreamPaddingOpening
open GateStreamPaddingObservation (observedSlice loaded_layout)
open SharedOpeningProgram (Hardware)
open OpeningControlledGate (Word)
open private OwfCommit.ProverResponseLaw.insert_isometry from OwfCommit.Arguments.Graph.ProverResponseLaw

def selected (H : Hardware) (n d q : ℕ) (query : Message) : Word q :=
  match load H n d query with
  | none => []
  | some L => (interpretAt Block.forward q L.result.output).getD []

theorem selected_loaded (H : Hardware) (n d : ℕ) (query : Message) {L : Loaded d}
    (loaded : load H n d query = some L) (s : ℕ) :
    selected H n d (L.block.qubits+s) query = CHVStartupWirePadding.padWord s L.block.forward := by
  simp only [selected,loaded,interpretAt_forward_add (load_some H n d query loaded).2 s,Option.getD_some]

theorem selected_rejected (H : Hardware) (n d q : ℕ) (query : Message)
    (bad : load H n d query = none) : selected H n d q query = [] := by simp [selected,bad]

noncomputable section
open scoped Classical

def compress {q w : ℕ} (E : Fin (2^q) ↪ Fin (2^w)) (W : Word w) : Operator (2^q) :=
  (ProverResponseLaw.insert E)ᴴ * (run W * ProverResponseLaw.insert E)

theorem compress_eq {q w : ℕ} (E : Fin (2^q) ↪ Fin (2^w)) (W : Word w) (U : Operator (2^q))
    (restored : run W * ProverResponseLaw.insert E = ProverResponseLaw.insert E * U) :
    compress E W = U := by
  rw [compress,restored,← Matrix.mul_assoc,OwfCommit.ProverResponseLaw.insert_isometry,Matrix.one_mul]

/-- Slice a physical call at the original measured outcome. The computation is
valid on every initialized column, hence also on all off-diagonal inputs. -/
theorem slice (H : Hardware) (n d : ℕ) (query : Message) {L : Loaded d} (loaded : load H n d query = some L)
    (s : ℕ) {w : ℕ} (E : Fin (2^(L.block.qubits+s)) ↪ Fin (2^w)) (W : Word w)
    (restored : run W * ProverResponseLaw.insert E = ProverResponseLaw.insert E *
      run (selected H n d (L.block.qubits+s) query)) (a : Fin (2^L.word.env)) :
    observedSlice (loaded_layout L) s (compress E W) a = CHVStartupWirePadding.extendMatrix
      ((MeasuredGateError.kraus d (2^L.word.env) L.word.columns a).submatrix (Fin.cast L.dim) (Fin.cast L.dim)) := by
  rw [compress_eq E W _ restored,selected_loaded H n d query loaded s,
    GateStreamPaddingObservation.run_pad_slice,GateStreamPaddingObservation.loaded_originalSlice]

/-- Sum precisely the environment outcomes reported by the native observer.
The reference-system size and the input operator are unrestricted. -/
theorem reported_branch (H : Hardware) (n d : ℕ) (query : Message) {L : Loaded d}
    (loaded : load H n d query = some L) (s ref : ℕ) {w : ℕ}
    (E : Fin (2^(L.block.qubits+s)) ↪ Fin (2^w)) (W : Word w)
    (restored : run W * ProverResponseLaw.insert E = ProverResponseLaw.insert E *
      run (selected H n d (L.block.qubits+s) query))
    (y : Option (Message × Message)) (ρ : Operator (2^(Nat.clog 2 d+s)*ref)) :
    let report := SharedOpening.report (SharedOpeningProgram.guarded H.observer) n (true::query)
      (q := L.word.env)
    (∑ a, if report a = y then
      let K := RewindCircuit.extend ref (observedSlice (loaded_layout L) s (compress E W) a)
      K * ρ * Kᴴ else 0) =
    ∑ a, if report a = y then
      let K := RewindCircuit.extend ref (CHVStartupWirePadding.extendMatrix (s := s)
        ((MeasuredGateError.kraus d (2^L.word.env) L.word.columns a).submatrix (Fin.cast L.dim) (Fin.cast L.dim)))
      K * ρ * Kᴴ else 0 := by
  dsimp only
  apply Finset.sum_congr rfl
  intro a _
  rw [slice H n d query loaded s E W restored a]

end
end OwfCommit.NativeCallObservation
