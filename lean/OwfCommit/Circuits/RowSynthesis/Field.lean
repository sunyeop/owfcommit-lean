import OwfCommit.Circuits.RowSynthesis.Scatter
import OwfCommit.Circuits.RowSynthesis.Wiring

/-! Every physical layout has a private memory prefix, the row
workspace, a variable public field, two clean row wires, and the
reusable sign-machine scratch area. -/
namespace OwfCommit.RowSynthesisField

open Matrix SimulatorCost VerifierInputWalk FiniteGateSet
open RowSynthesisPorts RowSynthesisPulse RowSynthesisScatter RowSynthesisWiring
open HeavyParentInstrument
open RowOperatorSpec (Setup frame port port_apply memory)
open CHVFullSpaceNode (layout gate binary)
open RowSynthesisWalsh (Field)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000

variable {a b m n : ℕ}

def joined (f : Fin a ↪ Fin b) (g : Fin m ↪ Fin n) : Fin (a+m) ↪ Fin (b+n) where
  toFun := Fin.append (fun i => Fin.castAdd n (f i)) (fun j => Fin.natAdd b (g j))
  inj' i j := by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;>
      refine Fin.addCases (fun l => ?_) (fun l => ?_) j <;>
      simp only [Fin.append_left,Fin.append_right]
    · intro eq
      exact congrArg (Fin.castAdd _) (f.injective (Fin.ext (congrArg (@Fin.val (b+n)) eq)))
    · intro eq
      have h := congrArg Fin.val eq
      simp at h
      omega
    · intro eq
      have h := congrArg Fin.val eq
      simp at h
      omega
    · intro eq
      have h := congrArg Fin.val eq
      simp at h
      exact congrArg (Fin.natAdd _) (g.injective (Fin.ext h))

def more (a b : ℕ) : Fin a ↪ Fin (a+b) :=
  ⟨fun i => Fin.castAdd b i,fun _ _ h => Fin.ext (congrArg (@Fin.val (a+b)) h)⟩

@[simp] theorem more_apply (a b : ℕ) (i : Fin a) : more a b i = Fin.castAdd b i := rfl

def after (a b : ℕ) : Fin b ↪ Fin (a+b) where
  toFun := Fin.natAdd a
  inj' := fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val (a+b)) h))

variable {w d p k t : ℕ} {Q : Type}
    {P : Bits w → Program (Option (Bool × Q)) d} (S : Setup P p k)
    (pad : ℕ)
local notation "D" => CHVFullSpaceNode.dim P
local notation "q₀" => p+k+t+2
local notation "q₁" => p+k+t+2+pad

def front (i : Fin D) : Bits (p+k) :=
  Fin.append (memory S.dim ((layout P).symm i).1) (S.code ((layout P).symm i).2)

def data (x : Bits t) (i : Fin D) : Bits (q₀) :=
  Fin.append (Fin.append (front S i) x) (fun _ => false)

def panel (x : Bits t) (i : Fin D) : Bits (q₁) :=
  Fin.append (data S x i) (fun _ => false)

def wires (p k pad : ℕ) (f : Fin w ↪ Fin t) : Fin (p+k+w+2) ↪ Fin (p+k+t+2+pad) :=
  (joined (joined (Function.Embedding.refl _) f) (Function.Embedding.refl _)).trans
    (more _ pad)

theorem match_row (x : Bits t) (f : Fin w ↪ Fin t) (i : Fin D) :
    panel S pad x i ∘ wires p k pad f = source S (x ∘ f) i := by
  funext j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · refine Fin.addCases (fun b => ?_) (fun b => ?_) l <;>
      simp [wires,joined,panel,data,front,source,frame]
  · simp [wires,joined,panel,data,source]

theorem spectators (x : Bits t) (f : Fin w ↪ Fin t) (i j : Fin D) (l : Fin q₁)
    (h : l ∉ Set.range (wires p k pad f)) :
    panel S pad x i l = panel S pad x j l := by
  revert h
  refine Fin.addCases (fun l => ?_) (fun l => ?_) l
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · refine Fin.addCases (fun b => ?_) (fun b => ?_) l
      · intro bad
        exact (bad ⟨Fin.castAdd 2 (Fin.castAdd w b),by simp [wires,joined]⟩).elim
      · simp [panel,data]
    · simp [panel,data]
  · simp [panel]

def body (f : Fin w ↪ Fin t) : Steps (q₁) :=
  CircuitWiring.rename (wires p k pad f) (RowOperator.word S)

theorem applies (x : Bits t) (f : Fin w ↪ Fin t) :
    Moves (body S pad f) (place (panel S pad x)) (place (panel S pad x)) (gate P (x ∘ f)) :=
  moved S _ _ _ (match_row S pad x f) (spectators S pad x f)

def wire (p k : ℕ) {t : ℕ} (i : Fin t) : Fin (p+k+t+2) :=
  Fin.castAdd 2 (Fin.natAdd (p+k) i)

theorem wire_read (x : Bits t) (i : Fin D) (l : Fin t) :
    data S x i (wire p k l) = x l := by simp [data,wire]

def reply : Fin (p+k+t+2) := Fin.castAdd 2 (Fin.castAdd t (Fin.natAdd p S.reply))

theorem reply_read (x : Bits t) (i : Fin D) :
    data S x i (reply S) = binary P ((layout P).symm i).2 := by
  simp [reply,data,front,S.bit]

theorem panel_field (i : Fin D) :
    Field (fun j : Fin t => Fin.castAdd pad (wire p k j)) (fun x => panel S pad x i) :=
  left (left (right base (front S i)) (fun _ => false)) (fun _ => false)

end
end OwfCommit.RowSynthesisField
