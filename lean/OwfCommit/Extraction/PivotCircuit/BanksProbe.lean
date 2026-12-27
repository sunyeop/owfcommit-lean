import OwfCommit.Extraction.PivotCircuit.BanksGate

/-! Both finite success columns, including the switched response after
a record, tensor with identity across arbitrary spectator dimensions. -/
namespace OwfCommit.PivotCircuitBanksGate.Rows

open Matrix ClassicalInteraction HeavyParentInstrument
open CHVFullSpaceNode PivotCircuitBanksMatrix
open RowSynthesisCoin (Coin)
open RowSynthesisProjection (Label bitRead selectRow prepare accept pair)
open RowSynthesisRewind (clean)
open RowSynthesisFourier (row_gate twist fourier)
open RowSynthesisObserved (Tag out)
open RowSynthesisRead (expose success reply switched report)
open RowSynthesisBudget (probes grid)
open CHVIdealStrategy (signedEffect)
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 2200

variable {d D w s : ℕ} {Q : Type} {P : Bits w → Program (Option (Bool × Q)) d}
    {T : Bits w → Program (Option (Bool × Q)) D} {e : Fin d × Fin s ≃ Fin D}
    (R : Rows P T e) (c : Coin) (r : ℕ) (y : Bits (w+1))

local notation "E" => extra R.full (Label w c)

theorem test (h : Bits w) (b : Option Bool) :
    Copies R.full R.full (bitRead P y h b) (bitRead T y h b) := by
  cases b with
  | none => exact Copies.zero
  | some b => exact R.binary_copies _

theorem prep : Copies E R.full (prepare P c) (prepare T c) := by
  unfold prepare
  apply Copies.mul (f := E)
  · apply Copies.diag
    intro l
    exact R.gate_copies l.1
  · exact Copies.fair

theorem accept_copies : Copies E E (accept P c y) (accept T c y) :=
  Copies.diag fun l => R.test y l.1 l.2.1

theorem oracle (b : Bool) :
    Copies E E ((pair P c y).oracle b) ((pair T c y).oracle b) := by
  cases b
  · have h := R.accept_copies c y
    exact (h.add h).sub Copies.one
  · exact (R.prep c).mirror

theorem rewind_copies :
    Copies E R.full (clean (pair P c y) r) (clean (pair T c y) r) :=
  ((Copies.diag (R.oracle c y)).filter Copies.fair (@RowSynthesisDecision.majority r)).mul
    (R.prep c)

theorem signed (h : Bits w) :
    Copies R.full R.full (signedEffect (rows P) h) (signedEffect (rows T) h) := by
  rw [row_gate,row_gate]
  have H := R.gate_copies h
  exact (H.adj.mul (((R.binary_copies false).scale 2).sub Copies.one)).mul H

theorem twist_copies (h : Bits w) : Copies R.full R.full (twist P y h) (twist T y h) :=
  (R.signed h).scale _

theorem fourier_copies : Copies R.full R.full (fourier P y) (fourier T y) :=
  Copies.sum fun h => ((R.signed h).mul (Copies.one.scale _)).scale _

theorem record_copies (η : ℝ) (m : ℕ) :
    Copies R.full R.full (RowSynthesisRecord.column P η r m y)
      (RowSynthesisRecord.column T η r m y) :=
  ((Copies.diag (R.twist_copies y)).filter Copies.fair
    (@RowSynthesisDecision.rounded r (1-2*η) m)).mul (R.fourier_copies y)

theorem expose_copies {U : Operator (dim P)} {V : Operator (dim T)}
    (h : Copies R.full R.full U V) (x : Workspace P) :
    Copies e e (expose P x U) (expose T (R.slot x) V) := by
  intro i j a b
  have eq := h.mul R.init (basis P i x) j a b
  rw [R.at_basis] at eq
  exact eq

def tag : Tag P c ≃ Tag T c := Equiv.prodCongr (Equiv.refl _) R.slot
def recordTag : Bits (w+1) × Tag P c ≃ Bits (w+1) × Tag T c :=
  Equiv.prodCongr (Equiv.refl _) (R.tag c)

theorem response_tag (a : Tag P c) : reply T c (R.tag c a) = reply P c a := by
  have eq : out T c (R.tag c a) = out P c a := by
    simp only [out,tag,Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply,R.bit,R.ctl]
  rw [reply,reply,eq]

theorem switched_tag (a : Bits (w+1) × Tag P c) :
    report T c (R.recordTag c a) = report P c a := by
  change (reply T c (R.tag c a.2)).map _ = _
  rw [response_tag]
  rfl

theorem response (a : Tag P c) :
    Copies e e (success P c r y a) (success T c r y (R.tag c a)) :=
  R.expose_copies ((R.rewind_copies c (probes c r) y).part a.1) a.2

theorem switched_copies (a : Bits (w+1) × Tag P c) :
    Copies e e (switched P c r a) (switched T c r (R.recordTag c a)) :=
  R.expose_copies (((R.rewind_copies c (probes c r) a.1).part a.2.1).mul
    (R.record_copies (probes c r) a.1 c.η (grid c r))) a.2.2

end
end OwfCommit.PivotCircuitBanksGate.Rows
