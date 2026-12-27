import OwfCommit.Extraction.PivotCircuit.Address
import OwfCommit.Circuits.RowOperators.Spec

/-!
# Encoding the workspace of a pivot row

If each sender outcome has at most one Kraus operator, the workspace encoding is injective.
The initialized gate gives the product of the operations along each recorded path and zero
amplitude on unmatched records.
-/
namespace OwfCommit.PivotCircuitCode

open ClassicalInteraction NativeSenderOpening ProverInstruments Matrix
open CHVWireOracle CHVPivotColumnsNative CHVPivotColumns
open CHVFullSpaceNode (Workspace binary gate layout initRegister)
open PivotCircuitAddress
open scoped Classical
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

variable (C : Circuit) (live : Transcript → Bool) (offset pos w : ℕ) (q : Coordinate C)
  {cap : ℕ} (encode : ∀ s t x, Fin (C.send s t x).outcomes ↪ Bits cap)
  (single : ∀ s t x a, (C.send s t x).instrument.rank a ≤ 1)
  (extra : ℕ)

local notation "P" => CHVCoherentRow.rowProgram C live offset pos w q
local notation "time" => (offset + 2*pos)
local notation "row" => InteractiveHashing.encodeRow (n := w) pos
local notation "width₀" => width cap w extra

def bits : Workspace P → Bits width₀
  | none => fun _ => false
  | some ⟨h,z,k⟩ =>
    pack extra (pathBits C live time q (row h) encode z) h
      (spare C live time q (row h) encode z k) (binary P (some ⟨h,z,k⟩)) true

theorem bit (s : Workspace P) :
    bits C live offset pos w q encode extra s (flag cap w extra 0) = binary P s := by
  rcases s with _ | ⟨h,z,k⟩
  · rfl
  · rw [bits,pack_flag,ite_eq_left rfl]

theorem marked (s : Workspace P) :
    bits C live offset pos w q encode extra s (flag cap w extra 1) = s.isSome := by
  rcases s with _ | ⟨h,z,k⟩
  · rfl
  · rw [bits,pack_flag,ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    rfl

include single in
theorem bits_injective : Function.Injective (bits C live offset pos w q encode extra) := by
  intro x y eq
  have tag := congrFun eq (flag cap w extra 1)
  rw [marked,marked] at tag
  rcases x with _ | ⟨h,z,k⟩ <;> rcases y with _ | ⟨g,z',k'⟩ <;> try contradiction
  · rfl
  rw [bits,bits] at eq
  have fields := pack_injective eq
  have he := fields.2.1
  subst g
  have hz := pathBits_injective C live time q (row h) encode fields.1
  change z = z' at hz
  subst z'
  have hk := spare_injective C live time q (row h) encode single z fields.2.2
  change k = k' at hk
  subst k'
  rfl

def code (single : ∀ s t x a, (C.send s t x).instrument.rank a ≤ 1) :
    Workspace P ↪ Bits width₀ :=
  ⟨bits C live offset pos w q encode extra,bits_injective C live offset pos w q encode single extra⟩

abbrev Path (h : Bits w) := Chronological C live time q (row h)

def record (h : Bits w) (x : Path C live offset pos w q h) : Workspace P :=
  some ⟨h,x.1,encodeFine (prompt C live time q (row h)).instrument
    (fun a => (ack C live time q (row h) a).instrument) x.1 x.2⟩

def output (h : Bits w) (x : Path C live offset pos w q h) : Bits width₀ :=
  pack extra (pathBits C live time q (row h) encode x.1) h
    (fun _ => false) (binary P (record C live offset pos w q h x)) true

theorem live_code (h : Bits w) (x : Path C live offset pos w q h) :
    bits C live offset pos w q encode extra (record C live offset pos w q h x) =
    output C live offset pos w q encode extra h x := by
  unfold output record
  rw [bits,spare_zero]

theorem on_path (h : Bits w) (x : Path C live offset pos w q h) (i j : Fin C.memory) :
    (gate P h * initRegister P) (layout P (i,record C live offset pos w q h x)) j =
      chronologicalOperator C live time q (row h) x i j := by
  have u := CHVFullSpaceNode.initializedEntry P h i j (recordEmbedding C live time q (row h) x)
  have v := embedded_entry C live time q (row h) i j x
  rw [InstrumentDilation.embed_coordinate] at v
  exact u.trans v

/-- All unmatched paths give exactly zero, even at a fixed public row. -/
theorem off_path (h : Bits w) (s : Workspace P) (i j : Fin C.memory)
    (absent : ∀ x, s ≠ record C live offset pos w q h x) :
    (gate P h * initRegister P) (layout P (i,s)) j = 0 := by
  rcases s with _ | ⟨g,z,k⟩
  · exact CHVFullSpaceNode.initializedEntry P h i j none
  by_cases same : g = h
  · subst g
    have a := CHVFullSpaceNode.initializedEntry P h i j (some ⟨z,k⟩)
    have b := initialized_entry C live time q (row h) i j (some ⟨z,k⟩)
    rw [InstrumentDilation.embed_coordinate] at b
    cases eq : decodeRecord C live time q (row h) (some ⟨z,k⟩) with
    | none =>
      rw [eq] at b
      exact a.trans b
    | some x =>
      have e := recordEmbedding_decode C live time q (row h) _ _ eq
      apply False.elim
      apply absent x
      let lift : Record C live time q (row h) → Workspace P :=
        fun t => t.map (fun v => ⟨h,v⟩)
      exact congrArg lift e.symm
  · exact CHVFullSpaceNode.initializedForeign P h g same i j ⟨z,k⟩

theorem record_injective (h : Bits w) :
    Function.Injective (record C live offset pos w q h) := by
  intro x y e
  apply (recordEmbedding C live time q (row h)).injective
  let put := @Sigma.mk (Bits w)
    (fun g => Σ z : (P g).Path, Fin ((P g).instrument.rank z)) h
  exact congrArg some ((show Function.Injective put from sigma_mk_injective) (Option.some.inj e))

end
end OwfCommit.PivotCircuitCode
