import OwfCommit.Extraction.PivotCircuit.Transport
import OwfCommit.Simulation.Coherent.Shape
import OwfCommit.Circuits.Wiring.Insert

/-! Readdress a coherent controller from two flag wires followed by memory
and work to the memory, row workspace and retained public input layout. -/
namespace OwfCommit.PivotCircuitWire

open Matrix SimulatorCost FiniteGateSet
open VerifierInputWalk (Steps)
open CoherentSimulationShape (Setup physical workspace bits place)
open UniformWordMachine (Machine)
open CircuitWiring (rename)
open RowOperatorSpec (frame)
open PivotCircuitTransport (load)
open ProverResponseLaw (insert)
open scoped Classical
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000

abbrev width (n s : ℕ) := (n+1)+(2+s)
abbrev total (p n s w : ℕ) := p + width n s + w

variable (p n s w : ℕ)

def mem (i : Fin p) : Fin (total p n s w) := Fin.castAdd w (Fin.castAdd (width n s) i)
def out (j : Fin (n+1)) : Fin (total p n s w) :=
  Fin.castAdd w (Fin.natAdd p (Fin.castAdd (2+s) j))
def aux (j : Fin 2) : Fin (total p n s w) :=
  Fin.castAdd w (Fin.natAdd p (Fin.natAdd (n+1) (Fin.castAdd s j)))

def wire : Fin (p+n+2) → Fin (total p n s w) :=
  Fin.cons (aux p n s w 0) (Fin.cons (aux p n s w 1)
    (Fin.append (mem p n s w) (fun j : Fin n => out p n s w (Fin.castAdd 1 j))))

def pack {n s : ℕ} (z : Bits n) (u : Bits s) (a : Bits 2) : Bits (width n s) :=
  Fin.append (Fin.append z (fun _ : Fin 1 => true)) (Fin.append a u)

def widen (h : Bits w) (x : Bits (p+n+2)) : Bits (total p n s w) :=
  Fin.append (Fin.append (fun i : Fin p => x (Fin.castAdd n i).succ.succ)
    (pack (fun j : Fin n => x (Fin.natAdd p j).succ.succ)
      (fun _ : Fin s => false) (fun a => if a = 0 then x 0 else x (Fin.succ 0)))) h

theorem inside (h : Bits w) (x : Bits (p+n+2)) :
    widen p n s w h x ∘ wire p n s w = x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [wire,widen,pack,aux]
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [wire,widen,pack,aux]
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · simp [wire,widen,pack,mem]
  · simp [wire,widen,pack,out]

def wires : Fin (p+n+2) ↪ Fin (total p n s w) where
  toFun := wire p n s w
  inj' := by
    intro i j eq
    let x : Bits (p+n+2) := fun k => decide (k = i)
    have e := congrArg (widen p n s w (fun _ => false) x) eq
    change (widen p n s w _ x ∘ wire p n s w) i = (widen p n s w _ x ∘ wire p n s w) j at e
    rw [inside] at e
    simpa [x,eq_comm] using e

theorem outside (h : Bits w) (x y : Bits (p+n+2)) (i : Fin (total p n s w))
    (off : i ∉ Set.range (wires p n s w)) :
    widen p n s w h x i = widen p n s w h y i := by
  change i ∉ Set.range (wire p n s w) at off
  revert off
  refine Fin.addCases (fun j => ?_) (fun b => ?_) i
  · refine Fin.addCases (fun a => ?_) (fun j => ?_) j
    · intro e
      exact False.elim (e ⟨(Fin.castAdd n a).succ.succ,by simp [wire,mem]⟩)
    refine Fin.addCases (fun b => ?_) (fun c => ?_) j
    · refine Fin.addCases (fun a => ?_) (fun z => ?_) b
      · intro e
        exact False.elim (e ⟨(Fin.natAdd p a).succ.succ,by simp [wire,out]⟩)
      · simp [widen,pack]
    · refine Fin.addCases (fun a => ?_) (fun z => ?_) c
      · intro e
        fin_cases a
        · exact False.elim (e ⟨0,by simp [wire,aux]⟩)
        · exact False.elim (e ⟨Fin.succ 0,by simp [wire,aux]⟩)
      · simp [widen,pack]
  · simp [widen]

def seat (h : Bits w) :=
  CircuitWiringInsert.insert (wires p n s w) (widen p n s w h) (inside p n s w h)

theorem run_seat (h : Bits w) (steps : Steps (p+n+2)) :
    run (rename (wires p n s w) steps) * insert (seat p n s w h) =
      insert (seat p n s w h) * run steps :=
  CircuitWiringInsert.run_insert _ _ (inside p n s w h) (outside p n s w h) steps

def field {n s : ℕ} (z : Bits n) (u : Bits s) := pack z u (fun _ => false)

theorem seat_place {d : ℕ} (B : Setup) (M : Machine) (dim : d = 2^B.p) (h : Bits w)
    (z : List Bool) :
    insert (seat B.p (workspace B M) s w h) * insert (place B M dim.symm z) =
      insert (load dim (field (bits (workspace B M) z) (fun _ : Fin s => false)) h) := by
  have eq (i : Fin d) :
      seat B.p (workspace B M) s w h (place B M dim.symm z i) =
        load dim (field (bits (workspace B M) z) (fun _ : Fin s => false)) h i := by
    simp only [seat,CircuitWiringInsert.insert,place,load,Function.Embedding.coeFn_mk,
      CanonicalFlagCoordinates.basis_address,Equiv.symm_apply_apply]
    apply congrArg (basis _)
    simp only [widen,Fin.cons_succ,Fin.cons_zero,Fin.append_left,Fin.append_right,ite_self]
    rfl
  ext j i : 1
  simp [Matrix.mul_apply, ProverResponseLaw.insert, mul_ite, eq]

end
end OwfCommit.PivotCircuitWire
