import V19SlotProofLayout
import V19SlotProofExtend

/-! Simultaneous physical placement of two record slots on a shared
private register. The two live flags and borrowed wires stay disjoint. -/
namespace OwfCommit.V19SlotProofNested

open ClassicalInteraction Matrix SimulatorCost V19FiniteGateSet
open V19OpeningControlledGate (Word)
open V19OpeningNativeControl (encoding bits dataWire enableWire scratchWire)
open InstrumentDilation (blank workspace coordinate embed)
open ProverResponseLaw (insert)
open V19CoherentProofPad (zeros port port_inj port_basis ports memory)
open V19SlotProofLayout (slot slot_coord raw)
open V19HeavyWorkspaceSender (Layout instrument)
open V19SlotProofExtend (wide wide_entry)
open scoped Classical

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} [Fintype X] [Fintype Y] {p d j k : ℕ}

abbrev Tag (J : Instrument X d) (j : ℕ) := (Σ z, Fin (J.rank z)) ↪ Bits j

variable (J : Instrument X d) (E : Instrument Y d) (dim : 2^p = d)
    (t : Tag J j) (u : Tag E k)

def tape (J : Instrument X d) (t : Tag J j) :
    InstrumentDilation.Record J → Bits (j+2)
  | none => bits false (zeros j)
  | some r => bits true (t r)

theorem tape_inj : Function.Injective (tape J t) := by
  rintro (_ | x) (_ | y) h
  · rfl
  · have e := congrFun h (enableWire j)
    simp [tape] at e
  · have e := congrFun h (enableWire j)
    simp [tape] at e
  · have e : t x = t y := by
      funext i
      simpa [tape] using congrFun h (dataWire i)
    exact congrArg some (t.injective e)

def label (J : Instrument X d) (t : Tag J j) : Fin (workspace J) ↪ Bits (j+2) :=
  (InstrumentDilation.index J).symm.toEmbedding.trans ⟨tape J t,tape_inj J t⟩

@[simp] theorem label_at (r : InstrumentDilation.Record J) :
    label J t (InstrumentDilation.index J r) = tape J t r := by
  simp [label]

@[simp] theorem label_blank : label J t (blank J) = zeros (j+2) := by
  rw [blank,label_at,tape]
  funext z
  refine Fin.addCases (fun i => ?_) (fun i : Fin 2 => ?_) z
  · rw [V19OpeningNativeControl.bits_data]
    rfl
  · simp [bits,zeros]

def endWire (p k : ℕ) (i : Fin (k+2)) : Fin (p+k+2) :=
  ⟨p+i.val,by rw [Nat.add_assoc]; exact Nat.add_lt_add_left i.isLt p⟩

def startWire (p k : ℕ) (i : Fin p) : Fin (p+k+2) := Fin.castAdd 2 (Fin.castAdd k i)

theorem head (i : Fin d) (z : Fin (workspace J)) (a : Fin p) :
    (basis _).symm (slot J dim t (finProdFinEquiv (i,z))) (startWire p j a) = memory dim i a := by
  obtain ⟨r,rfl⟩ := (InstrumentDilation.index J).surjective z
  change (basis _).symm (slot J dim t (coordinate J (i,r))) _ = _
  rw [slot_coord]
  cases r <;> simp only [raw,port_basis,V19OpeningNativeControl.encoding_at,
    Equiv.symm_apply_apply,startWire,V19OpeningNativeControl.bits_data,Fin.append_left]

theorem suffix (i : Fin d) (z : Fin (workspace J)) (a : Fin (j+2)) :
    (basis _).symm (slot J dim t (finProdFinEquiv (i,z))) (endWire p j a) = label J t z a := by
  obtain ⟨r,rfl⟩ := (InstrumentDilation.index J).surjective z
  change (basis _).symm (slot J dim t (coordinate J (i,r))) _ = _
  rw [slot_coord,label_at]
  refine Fin.addCases (fun v => ?_) (fun b : Fin 2 => ?_) a
  · rw [show endWire p j (Fin.castAdd 2 v) = dataWire (Fin.natAdd p v) by rfl]
    cases r <;> simp only [raw,port_basis,V19OpeningNativeControl.encoding_at,
      Equiv.symm_apply_apply,tape,V19OpeningNativeControl.bits_data,Fin.append_right]
  · rw [show endWire p j (Fin.natAdd j b) = Fin.natAdd (p+j) b by
      apply Fin.ext; change p+(j+b.val) = p+j+b.val; exact (Nat.add_assoc _ _ _).symm]
    cases r <;> simp [raw,port_basis,tape,bits]

abbrev inner (J : Instrument X d) := Layout.product d (workspace J)
abbrev outer (J : Instrument X d) (E : Instrument Y d) :=
  Layout.product (d * workspace J) (workspace E)

def trial {q : ℕ} (s : Fin (d * workspace J) ↪ Fin (2^q)) (k : ℕ) :=
  s.trans (port (p := q) rfl (zeros (k+2)))

def both : Fin ((d * workspace J) * workspace E) ↪ Fin (2^(p+j+2+(k+2))) where
  toFun x :=
    let r := finProdFinEquiv.symm x
    port (p := p+j+2) rfl (label E u r.2) (slot J dim t r.1)
  inj' := by
    intro x y eq
    have h := port_inj eq
    exact finProdFinEquiv.symm.injective
      (Prod.ext ((slot J dim t).injective h.2) ((label E u).injective h.1))

theorem both_at (x : Fin (d*workspace J)) (y : Fin (workspace E)) :
    both J E dim t u (finProdFinEquiv (x,y)) =
      port (p := p+j+2) rfl (label E u y) (slot J dim t x) := by
  change port (p := p+j+2) rfl (label E u (finProdFinEquiv.symm (finProdFinEquiv (x,y))).2)
    (slot J dim t (finProdFinEquiv.symm (finProdFinEquiv (x,y))).1) = _
  rw [Equiv.symm_apply_apply]

theorem both_blank (x : Fin (d*workspace J)) :
    both J E dim t u (finProdFinEquiv (x,blank E)) =
      trial J (slot J dim t) k x := by
  rw [both_at,label_blank]
  rfl
 
theorem layout (x : Fin (d*workspace J)) (y : Fin (workspace E)) :
    (basis _).symm (both J E dim t u (finProdFinEquiv (x,y))) =
      Fin.append ((basis _).symm (slot J dim t x)) (label E u y) := by
  rw [both_at,port_basis,Equiv.symm_apply_apply]
  rfl

end
end OwfCommit.V19SlotProofNested
