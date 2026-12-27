import OwfCommit.Circuits.Gates.GateStreamPaddingOpening
import OwfCommit.Protocol.Traffic.CanonicalFlagCoordinates

/-! Read only the original environment from a widened forward gate stream. -/
namespace OwfCommit.GateStreamPaddingObservation

open Matrix ProverInstruments SimulatorCost FiniteGateSet CHVStartupWirePadding
open GateStream GateStreamPadding GateStreamPaddingOpening
open SharedOpening SharedOpeningProgram

open private OwfCommit.InstrumentDilation.discard_slice from OwfCommit.Quantum.InstrumentDilation
open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors

noncomputable section
open scoped Classical

/-- The Kraus slice for an original environment outcome, with that environment
initialized to zero and the common suffix retained on both sides. -/
def observedSlice {p e q : ℕ} (layout : p+e = q) (s : ℕ)
    (A : Operator (2^(q+s))) (w : Fin (2^e)) : Operator (2^(p+s)) :=
  fun a b =>
    let (i,u) := (pairBasis p s).symm a
    let (j,v) := (pairBasis p s).symm b
    let index := Fin.cast (congrArg (2^·) layout)
    A (pairBasis q s (index (pairBasis p e (i,w)),u))
      (pairBasis q s (index (pairBasis p e (j,0)),v))

def originalSlice {p e q : ℕ} (layout : p+e = q)
    (A : Operator (2^q)) (w : Fin (2^e)) : Operator (2^p) :=
  fun i j => A (Fin.cast (congrArg (2^·) layout) (pairBasis p e (i,w)))
    (Fin.cast (congrArg (2^·) layout) (pairBasis p e (j,0)))

theorem run_pad_slice {p e q : ℕ} (layout : p+e = q) (s : ℕ)
    (l : List (Step gates (2^q))) (w : Fin (2^e)) :
    observedSlice layout s (run (padWord s l)) w = extendMatrix (originalSlice layout (run l) w) := by
  ext a b : 1
  obtain ⟨⟨i,u⟩,rfl⟩ := (pairBasis p s).surjective a
  obtain ⟨⟨j,v⟩,rfl⟩ := (pairBasis p s).surjective b
  simp only [observedSlice, Equiv.symm_apply_apply, run_pad_entry, extendMatrix_entry, originalSlice]

theorem interpretAt_forward_slice {p e : ℕ} {input : List Bool} {b : Block}
    (decoded : GateStream.decode input = some b) (layout : p+e = b.qubits)
    (s : ℕ) (w : Fin (2^e)) :
    (interpretAt Block.forward (b.qubits+s) input).map (fun l => observedSlice layout s (run l) w) =
      some (extendMatrix (originalSlice layout (run b.forward) w)) := by
  rw [interpretAt_forward_add decoded s, Option.map_some, run_pad_slice]

private theorem word_kraus_entry {d : ℕ} (W : Word d d) (w : Fin (2^W.env)) (i j : Fin d) :
    MeasuredGateError.kraus d (2^W.env) W.columns w i j =
      run W.gates (finProdFinEquiv (i,w)) (W.blank j) := by
  rw [MeasuredGateError.kraus, OwfCommit.InstrumentDilation.discard_slice]
  change (run W.gates * ProverResponseLaw.insert W.blank) _ _ = _
  rw [OwfCommit.NativeResponseSectors.multiply_insert]

private theorem cast_pair {p e q d : ℕ} (layout : p+e = q) (dim : 2^p = d)
    (dims : 2^q = d*2^e) (i : Fin (2^p)) (w : Fin (2^e)) :
    Fin.cast dims (Fin.cast (congrArg (2^·) layout) (pairBasis p e (i,w))) =
      finProdFinEquiv (Fin.cast dim i,w) := by
  apply Fin.ext
  change (pairBasis p e (i,w)).val = w.val + 2^e * i.val
  rw [pairBasis_apply, CanonicalFlagCoordinates.basis_append_val, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  ring

private theorem run_cast {a b : ℕ} (same : a = b) (l : List (Step gates a)) (i j : Fin a) :
    run (same ▸ l) (Fin.cast same i) (Fin.cast same j) = run l i j := by
  subst b
  rfl

theorem loaded_layout {d : ℕ} (L : Loaded d) : Nat.clog 2 d + L.word.env = L.block.qubits := by
  rw [L.word_env, Nat.add_sub_of_le L.fit]

theorem loaded_originalSlice {d : ℕ} (L : Loaded d) (w : Fin (2^L.word.env)) :
    originalSlice (loaded_layout L) (run L.block.forward) w =
      (MeasuredGateError.kraus d (2^L.word.env) L.word.columns w).submatrix
        (Fin.cast L.dim) (Fin.cast L.dim) := by
  obtain ⟨dims,forward⟩ := L.word_forward
  ext i j : 1
  rw [Matrix.submatrix_apply, word_kraus_entry, L.word_blank, forward]
  rw [← cast_pair (loaded_layout L) L.dim dims i w,
    ← cast_pair (loaded_layout L) L.dim dims j 0, run_cast]
  rfl

/-- The loaded widened stream has the native send's original environment Kraus
operator on memory, tensored with identity on the entire retained suffix. -/
theorem loaded_forward_slice (H : Hardware) (n d : ℕ) (q : Query) {L : Loaded d}
    (loaded : load H n d q.encode = some L) (s : ℕ) (w : Fin (2^L.word.env)) :
    (interpretAt Block.forward (L.block.qubits+s) L.result.output).map
      (fun l => observedSlice (loaded_layout L) s (run l) w) =
      some (extendMatrix ((MeasuredGateError.kraus d (2^L.word.env) L.word.columns w).submatrix
        (Fin.cast L.dim) (Fin.cast L.dim))) := by
  rw [interpretAt_forward_slice (load_some H n d q.encode loaded).2, loaded_originalSlice]

theorem loaded_observer_input (H : Hardware) (n d : ℕ) (q : Query) {L : Loaded d}
    (loaded : load H n d q.encode = some L) :
    let W := adaptivePhysical H n d q
    ∀ w : Fin (2^W.1.env),
      (W.1.send (guarded H.observer) n W.2).report w =
        decodeReport (observe (guarded H.observer) n
          ((true::q.encode) ++ List.ofFn ((basis W.1.env).symm w))).val := by
  rw [adaptivePhysical_loaded H n d q loaded]
  dsimp only
  intro w
  rfl

end
end OwfCommit.GateStreamPaddingObservation
