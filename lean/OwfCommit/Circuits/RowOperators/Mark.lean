import OwfCommit.Circuits.RowOperators.Exchange

/-! A single addressed CNOT copies the nonblank bit to the control line.
The inverse clears that line on the entire logical sender space. -/
namespace OwfCommit.RowOperatorMark

open Matrix ClassicalInteraction SimulatorCost HeavyParentInstrument
open FiniteGateSet (basis stepOf step_forward cnot_entry)
open VerifierInputWalk (Steps)
open OpeningNativeControl (bits dataWire enableWire encoding encoding_at)
open RowOperatorSpec (Setup data port frame frame_injective)
open RowOperatorExchange (record enable)
open CHVFullSpaceNode (layout)
open ProverResponseLaw (insert)
open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {p k w d n : ℕ} {Q : Type} {P : Bits w → Program (Option (Bool × Q)) d}

theorem encoding_inj {b c : Bool} {i j : Fin (2^n)}
    (e : encoding b i = encoding c j) : i = j ∧ b = c := by
  obtain ⟨a,rfl⟩ := (basis n).surjective i
  obtain ⟨z,rfl⟩ := (basis n).surjective j
  rw [encoding_at,encoding_at,(basis _).injective.eq_iff] at e
  constructor
  · apply congrArg (basis n)
    funext u
    simpa using congrFun e (dataWire u)
  · simpa using congrFun e (enableWire n)

theorem separate (i : Fin n) : dataWire i ≠ enableWire n := by
  intro e
  have h := congrArg Fin.val e
  change i.val = n+0 at h
  omega

def toggle (i : Fin n) : Steps (n+2) :=
  [stepOf (.cnot (dataWire i) (enableWire n) (separate i)) false]

theorem toggle_entry (i : Fin n) (x : Bits n) (j : Fin (2^(n+2))) :
    run (toggle i) j (encoding false (basis n x)) =
      if j = encoding (x i) (basis n x) then 1 else 0 := by
  obtain ⟨y,rfl⟩ := (basis (n+2)).surjective j
  simp only [toggle,run,Matrix.one_mul,step_forward,encoding_at,cnot_entry,
    OpeningNativeControl.bits_data,OpeningNativeControl.bits_enable,
    Bool.false_xor,enable,(basis _).injective.eq_iff]

variable (S : Setup P p k)
local notation "D" => CHVFullSpaceNode.dim P

def mark : Steps (p+k+w+2) := toggle (record p w S.tag)

def enabled (P : Bits w → Program (Option (Bool × Q)) d) (i : Fin (CHVFullSpaceNode.dim P)) : Bool :=
  ((layout P).symm i).2.isSome

def marked (h : Bits w) : Fin D ↪ Fin (2^(p+k+w+2)) where
  toFun i := encoding (enabled P i) (data (P := P) S.dim S.code h i)
  inj' _ _ e := (data (P := P) S.dim S.code h).injective (encoding_inj e).1

theorem act (h : Bits w) :
    run (mark S) * insert (port S h) = insert (marked S h) := by
  ext i j : 1
  rw [OwfCommit.NativeResponseSectors.multiply_insert]
  let x := frame S.dim ((layout P).symm j).1 (S.code ((layout P).symm j).2) h
  change run (toggle (record p w S.tag)) i (encoding false (basis _ x)) =
    if i = encoding (enabled P j) (basis _ x) then 1 else 0
  rw [toggle_entry]
  have bit : x (record p w S.tag) = enabled P j := by simp [x,record,frame,S.marked,enabled]
  rw [bit]

theorem apart {h g : Bits w} (ne : g ≠ h) (i j : Fin D) :
    marked S g i ≠ marked S h j := by
  intro e
  have z := (encoding_inj e).1
  exact ne (frame_injective S.dim ((basis _).injective z)).2.2

theorem unmark (h : Bits w) :
    run (backward (mark S)) * insert (marked S h) = insert (port S h) := by
  have u := Matrix.mem_unitaryGroup_iff'.mp
    (Matrix.mem_unitaryGroup_iff.mpr (run_unitary (mark S)))
  change (run (mark S))ᴴ * run (mark S) = 1 at u
  rw [run_backward,← act,← Matrix.mul_assoc,u,Matrix.one_mul]

end
end OwfCommit.RowOperatorMark
