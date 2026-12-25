import V19PivotProofCode

/-! Exact transport of the two chronological sends to the initialized
columns of the uncompressed full-space row gate. The spare zero columns
are retained as orthogonal addresses. -/
namespace OwfCommit.V19PivotProofTransport

open ClassicalInteraction NativeSenderOpening ProverInstruments Matrix SimulatorCost
open V19CHVWireOracle V19CHVPivotColumnsNative V19CHVPivotColumns
open V19CHVFullSpaceNode (Workspace binary gate layout initRegister)
open V19PivotProofAddress V19PivotProofCode V19RowProofSpec
open ProverResponseLaw (insert)
open V19FiniteGateSet (basis)
open V19DecodeProofWalk (Steps)
open scoped Classical
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1800

variable (C : Circuit) (live : Transcript → Bool) (offset pos w : ℕ) (q : Coordinate C)
  {cap : ℕ} (encode : ∀ s t x, Fin (C.send s t x).outcomes ↪ Bits cap)
  (single : ∀ s t x a, (C.send s t x).instrument.rank a ≤ 1)
  (extra : ℕ) {p : ℕ} (dim : C.memory = 2^p)

local notation "P₀" => V19CHVCoherentRow.rowProgram C live offset pos w q
local notation "time" => (offset + 2*pos)
local notation "row" => InteractiveHashing.encodeRow (n := w) pos
local notation "k₀" => width cap w extra
local notation "code₀" => code C live offset pos w q encode extra single
local notation "stored" => record C live offset pos w q

def load {d : ℕ} (e : d = 2^p) {k w : ℕ} (z : Bits k) (h : Bits w) :
    Fin d ↪ Fin (2^(p+k+w)) where
  toFun a := basis _ (frame e a z h)
  inj' _ _ eq := (frame_injective e ((basis _).injective eq)).1

theorem on_data (h : Bits w) (x : Path C live offset pos w q h) (i : Fin C.memory) :
    data (P := P₀) dim code₀ h (layout P₀ (i,stored h x)) =
      load dim (output C live offset pos w q encode extra h x) h i := by
  simp only [data,load,Function.Embedding.coeFn_mk,Equiv.symm_apply_apply,code,live_code]

theorem columns (h : Bits w) :
    insert (data (P := P₀) dim code₀ h) * (gate P₀ h * initRegister P₀) =
      ∑ x : Path C live offset pos w q h,
        insert (load dim (output C live offset pos w q encode extra h x) h) *
          chronologicalOperator C live time q (row h) x := by
  ext i j : 1
  rw [Matrix.mul_apply,← (layout P₀).sum_comp,Fintype.sum_prod_type, Matrix.sum_apply]
  conv_rhs =>
    arg 2
    ext x
    rw [Matrix.mul_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have inj := record_injective C live offset pos w q h
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (stored h))), Finset.sum_image inj.injOn]
  · exact Finset.sum_congr rfl fun x _ => by rw [on_path]; simp only [ProverResponseLaw.insert,on_data]
  · intro s _ hs
    have absent (x) : s ≠ stored h x := fun eq => hs (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,eq.symm⟩)
    rw [off_path C live offset pos w q h s a j absent, mul_zero]

def setup (W : Steps (p+k₀+w))
    (runs : ∀ h, run W * insert (blank dim k₀ h) =
      ∑ x : Path C live offset pos w q h,
        insert (load dim (output C live offset pos w q encode extra h x) h) *
          chronologicalOperator C live time q (row h) x) :
    Setup P₀ p k₀ where
  dim := dim
  code := code₀
  nil := rfl
  reply := flag cap w extra 0
  bit := V19PivotProofCode.bit C live offset pos w q encode extra
  tag := flag cap w extra 1
  marked := marked C live offset pos w q encode extra
  init := W
  prepared h := (runs h).trans (columns C live offset pos w q encode single extra dim h).symm

end
end OwfCommit.V19PivotProofTransport
