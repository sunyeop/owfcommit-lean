import V19EmitProofField
import V19EmitProofPacket

/-! Access to physical row data through the common sign interface. -/
namespace OwfCommit.V19EmitProofLenses

open V19EmitProofField V19EmitProofWiring V19HeavyParentInstrument
open V19EmitProofPacket (Packet values field)
open V19ProbeProofLoad (Address)
open V19RowProofSpec (Setup)
open V19CHVFullSpaceNode (layout)
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000

variable {w d p j t n : ℕ} {Q : Type} {P : Bits w → Program (Option (Bool × Q)) d}
  (S : Setup P p j) (pad : ℕ)
local notation "D" => V19CHVFullSpaceNode.dim P

def span (p j : ℕ) (f : Fin n ↪ Fin t) : Packet (p+j+t+2) :=
  field (wire p j ∘ f)

def atWire (p j : ℕ) (i : Fin t) : Address (p+j+t+2) :=
  Sum.inr (wire p j i)

def output (S : Setup P p j) : Address (p+j+t+2) := Sum.inr (reply S)

def coordinates (p j pad : ℕ) (f : Fin n ↪ Fin t) : Fin n → Fin (p+j+t+2+pad) :=
  fun i => Fin.castAdd pad (wire p j (f i))

theorem span_eq (x : Bits t) (i : Fin D) (f : Fin n ↪ Fin t) :
    values (span p j f) (data S x i) = List.ofFn (x ∘ f) := by
  rw [span,V19EmitProofPacket.values_field]
  exact congrArg (fun y : Bits n => List.ofFn y) (funext fun l => wire_read S x i (f l))

theorem atWire_eq (x : Bits t) (i : Fin D) (l : Fin t) :
    V19ProbeProofLoad.read (atWire p j l) (data S x i) = x l := wire_read S x i l

theorem output_eq (x : Bits t) (i : Fin D) :
    V19ProbeProofLoad.read (output S) (data S x i) = V19EmitProofDiagonal.reply P i :=
  reply_read S x i

theorem inject {x y : Bits t} {i k : Fin D} (eq : panel S pad x i = panel S pad y k) :
    i = k ∧ x = y := by
  obtain ⟨a,b⟩ := right_inj (right_inj (right_inj eq).1).1
  obtain ⟨l,r⟩ := right_inj a
  exact ⟨(layout P).symm.injective (Prod.ext (V19RowProofSpec.memory_injective S.dim l)
    (S.code.injective r)),b⟩

theorem window (f : Fin n ↪ Fin t) (e : Bits n → Bits t)
    (h : V19EmitProofWalsh.Field f e) (i : Fin D) :
    V19EmitProofWalsh.Field (coordinates p j pad f) (fun x => panel S pad (e x) i) :=
  compose h (panel_field S pad i)

end
end OwfCommit.V19EmitProofLenses
