import V19EmitProofStable
import V19EmitProofLenses
import V19EmitProofEnabled
import V19EmitProofRequest

/-! A valid workspace encoding remains valid even on rejected paths.
This avoids any need to test whether a measured bit string is the
encoding of a full Kraus label. -/
namespace OwfCommit.V19EmitProofDomain

open Matrix SimulatorCost V19DecodeProofWalk V19FiniteGateSet
open V19HeavyParentInstrument V19EmitProofField V19EmitProofPulse V19EmitProofPorts
open V19EmitProofLenses V19EmitProofSupport V19EmitProofStable V19EmitProofRequest
open V19EmitProofEnabled (around)
open V19EmitProofPacket (values)
open V19EmitProofWalsh (ket)
open V19RowProofSpec (Setup)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

section
variable {p : ℕ} {S : Set (Bits p)} {u v : Steps p}

theorem around_keeps (a : Keeps S u) (b : Keeps S v) : Keeps S (around u v) :=
  (a.append b).append a.reverse

theorem empty (S : Set (Bits p)) : Keeps S [] := by simp [Keeps,run]

theorem step_keeps {h : Steps p} (a : Keeps S h) (b : Keeps S u) (c : Keeps S v) :
    Keeps S (V19EmitProofEnabled.step h u v) :=
  (a.append (b.append c)).append a

theorem of_head (x : Bits p) (i : Fin p)
    (in_set : ∀ b, Function.update x i b ∈ S) : stays S [stepOf (.h i)] x := by
  have h (b : Bool) : check S * ket (Function.update x i b) = ket (Function.update x i b) :=
    check_columns S (fun _ : Unit => Function.update x i b) (fun _ => in_set b)
  rw [stays,V19EmitProofWalsh.single,Matrix.mul_sum]
  exact Finset.sum_congr rfl (fun b _ => by rw [Matrix.mul_smul,h])

theorem of_wires {n : ℕ} {a : Fin n → Fin p} (h : ∀ i, Keeps S [stepOf (.h (a i))]) :
    Keeps S (V19EmitProofWalsh.wires a) := by
  induction n with
  | zero => simpa [V19EmitProofWalsh.wires] using empty S
  | succ n ih =>
    rw [V19EmitProofWalsh.wires,List.ofFn_succ]
    exact (h 0).append (ih (a := Fin.tail a) fun i => h i.succ)

end

variable {w d p j t n : ℕ} {Q : Type} {P : Bits w → Program (Option (Bool × Q)) d}
  (S : Setup P p j) (pad : ℕ)
local notation "D" => V19CHVFullSpaceNode.dim P

def valid (S : Setup P p j) (t pad : ℕ) : Set (Bits (p+j+t+2+pad)) :=
  {a | ∃ (x : Bits t) (i : Fin D), panel S pad x i = a}

theorem row (f : Fin w ↪ Fin t) :
    Keeps (valid S t pad) (body S pad f) := by
  apply full
  rintro _ ⟨x,i,rfl⟩
  exact covered (applies S pad x f) i (fun a => ⟨x,a,rfl⟩)

theorem h (i : Fin t) :
    Keeps (valid S t pad) [stepOf (.h (Fin.castAdd pad (wire p j i)))] := by
  apply full
  rintro _ ⟨x,b,rfl⟩
  exact of_head _ _ (fun z => ⟨Function.update x i z,b,panel_field S pad b x i z⟩)

theorem mix (f : Fin n ↪ Fin t) :
    Keeps (valid S t pad) (V19EmitProofWalsh.wires (coordinates p j pad f)) :=
  of_wires (fun i => h S pad (f i))

theorem call (R : Request (p+j+t+2)) (room : R.space ≤ pad)
    (ok : ∀ x : Bits (p+j+t+2), ∃ b, R.signer.Reads (values R.input x) b) :
    Keeps (valid S t pad) (R.word pad) := by
  apply full
  rintro _ ⟨x,i,rfl⟩
  obtain ⟨b,m⟩ := ok (data S x i)
  let f := fun _ : Unit => data S x i
  let e := fun _ : Unit => panel S pad x i
  let D₁ : Matrix Unit Unit ℂ := fun _ _ => V19EmitProofMoments.phase b
  have act : Moves (R.word pad) (place e) (place e) D₁ :=
    Request.phase_action R room f (fun _ => b) (fun _ => m) D₁
      (fun a k => by rw [ite_eq_left (Subsingleton.elim a k)])
  exact covered act () (fun _ => ⟨x,i,rfl⟩)

end
end OwfCommit.V19EmitProofDomain
