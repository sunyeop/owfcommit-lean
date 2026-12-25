import V19EmitProofLocal
import V19EmitProofLenses
import V19EmitProofSupport

/-! A change of parentheses in the physical width exposes the
private prefix and the measured environment. No gates are inserted. -/
namespace OwfCommit.V19EmitProofReform

open Matrix SimulatorCost ClassicalInteraction V19DecodeProofWalk V19HeavyParentInstrument
open V19EmitProofPulse V19EmitProofPorts V19EmitProofRegister V19EmitProofWord V19EmitProofRead
open V19EmitProofField V19EmitProofWiring V19CoherentProofPad V19FiniteGateSet
open V19CHVFullSpaceNode (Workspace layout)
open V19RowProofSpec (Setup)
open V19EmitProofSupport (check)
open V19FlowProofLocal (block)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

section
variable {w d p e q : ℕ} {Q : Type} (P : Bits w → Program (Option (Bool × Q)) d)
    (size : 2^p = d) (width : q = p+e) (l : Steps q)

def physical (size : 2^p = d) (width : q = p+e) (l : Steps q) :=
  typed size e (width ▸ l)

theorem physical_length : (physical size width l).gates.length = l.length := by
  subst q
  exact V19EmitProofWord.length _ _

def point (x : Bits e) (i : Fin d) : Bits q :=
  Fin.append (V19RowProofSpec.memory size.symm i) x ∘ Fin.cast width

theorem point_injective {x y : Bits e} {i j : Fin d}
    (h : point size width x i = point size width y j) : x = y := by
  subst q
  exact (right_inj (x := V19RowProofSpec.memory size.symm i)
    (y := V19RowProofSpec.memory size.symm j) (v := x) (w := y) h).2

def tag (output : Workspace P → Bits e) (i : Fin (V19CHVFullSpaceNode.dim P)) :=
  point size width (output ((layout P).symm i).2) ((layout P).symm i).1

theorem register_eq (output : Workspace P → Bits e) :
    place (tag P size rfl output) = register P size output := by
  ext i j : 1
  simp only [place,V19EmitProofWalsh.ket,register,ProverResponseLaw.insert,port_basis]
  rfl

theorem entry (input output : Workspace P → Bits e) (blank : input none = zeros e)
    (s : Workspace P) :
    block (physical size width l) (output s) =
      expose P s ((place (tag P size width output))ᴴ * run l * place (tag P size width input)) := by
  subst q
  rw [register_eq,register_eq]
  exact V19EmitProofRegister.entry P size output input blank l s

theorem reachable (input : Workspace P → Bits e) (blank : input none = zeros e)
    (R : Set (Bits q))
    (ok : check R * (run l * place (tag P size width input)) =
      run l * place (tag P size width input))
    (x : Bits e) (nz : block (physical size width l) x ≠ 0) :
    ∃ i : Fin d, point size width x i ∈ R := by
  subst q
  rw [register_eq] at ok
  have col := congrArg (fun M => M * V19CHVFullSpaceNode.initRegister P) ok
  simp only [Matrix.mul_assoc,V19EmitProofRegister.initial P size input blank] at col
  by_contra! impossible
  apply nz
  ext i j : 1
  change block (typed size e l) x i j = 0
  rw [V19EmitProofWord.entry]
  have law := congrFun (congrFun col (port size x i)) j
  have address : port size x i = basis (p+e) (point size rfl x i) := by
    rw [port_basis]
    rfl
  rw [check,Matrix.diagonal_mul,address,Equiv.symm_apply_apply,ite_eq_right (impossible i),
    zero_mul] at law
  rw [← address] at law
  simpa [Matrix.mul_apply,ProverResponseLaw.insert,mul_ite] using law.symm

end

def env (j t pad : ℕ) := j+t+2+pad
theorem shape (p j t pad : ℕ) : p+j+t+2+pad = p+env j t pad := by
  simp [env,Nat.add_assoc]

private theorem listed {a b : ℕ} (h : a = b) (x : Bits b) :
    List.ofFn (x ∘ Fin.cast h) = List.ofFn x := by subst a; rfl

variable {w d p j t : ℕ} {Q : Type} {P : Bits w → Program (Option (Bool × Q)) d}
  (S : Setup P p j) (pad : ℕ)

def mark (x : Bits t) (s : Workspace P) : Bits (env j t pad) :=
  Fin.append (Fin.append (Fin.append (S.code s) x) (fun _ => false)) (fun _ => false)

theorem mark_eq {x y : Bits t} {s h : Workspace P} (e : mark S pad x s = mark S pad y h) :
    x = y ∧ s = h := by
  obtain ⟨a,b⟩ := right_inj (right_inj (right_inj e).1).1
  exact ⟨b,S.code.injective a⟩

theorem list_append {a b : ℕ} (x : Bits a) (y : Bits b) :
    List.ofFn (Fin.append x y) = List.ofFn x ++ List.ofFn y := by
  rw [List.ofFn_add]
  simp

theorem link (x : Bits t) :
    panel S pad x = tag P S.dim.symm (shape p j t pad) (mark S pad x) := by
  funext i
  apply List.ofFn_injective
  rw [tag,point,listed]
  simp only [panel,data,front,mark,env,list_append,List.append_assoc]

end
end OwfCommit.V19EmitProofReform
