import OwfCommit.Extraction.CHV.FullSpaceNode
import OwfCommit.Extraction.CHV.QueryReflection
import OwfCommit.Simulation.VerifierInput.Walk
import OwfCommit.Opening.OpeningNativeControl

/-! The public row register is kept separate from the sender memory and
the encoding of all possible row records. The constructor only needs
the initialized columns of a physical preparation. -/
namespace OwfCommit.RowOperatorSpec

open Matrix ClassicalInteraction SimulatorCost HeavyParentInstrument
open CHVFullSpaceNode (Workspace layout binary gate initRegister)
open FiniteGateSet (basis)
open VerifierInputWalk (Steps)
open ProverResponseLaw (insert)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {w d p k : ℕ} {Q : Type} {P : Bits w → Program (Option (Bool × Q)) d}

def memory (dim : d = 2^p) (a : Fin d) : Bits p :=
  (basis p).symm (Fin.cast dim a)

theorem memory_injective (dim : d = 2^p) : Function.Injective (memory dim) := by
  intro a b eq
  exact Fin.ext (congrArg (fun i : Fin (2^p) => i.val) ((basis p).symm.injective eq))

theorem memory_surjective (dim : d = 2^p) : Function.Surjective (memory dim) := by
  intro x
  exact ⟨Fin.cast dim.symm (basis p x),by simp [memory]⟩

theorem split {n m : ℕ} {a b : Bits n} {x y : Bits m} (eq : Fin.append a x = Fin.append b y) :
    a = b ∧ x = y := by
  constructor
  · funext i
    simpa using congrFun eq (Fin.castAdd m i)
  · funext j
    simpa using congrFun eq (Fin.natAdd n j)

def frame (dim : d = 2^p) (a : Fin d) (s : Bits k) (h : Bits w) : Bits (p+k+w) :=
  Fin.append (Fin.append (memory dim a) s) h

theorem frame_injective (dim : d = 2^p) {a b : Fin d} {s t : Bits k} {h g : Bits w}
    (eq : frame dim a s h = frame dim b t g) : a = b ∧ s = t ∧ h = g := by
  obtain ⟨e,r⟩ := split eq
  obtain ⟨m,c⟩ := split e
  exact ⟨memory_injective dim m,c,r⟩

def blank (dim : d = 2^p) (k : ℕ) (h : Bits w) : Fin d ↪ Fin (2^(p+k+w)) where
  toFun a := basis _ (frame dim a (fun _ : Fin k => false) h)
  inj' _ _ eq := (frame_injective dim ((basis _).injective eq)).1

def data (dim : d = 2^p) (code : Workspace P ↪ Bits k) (h : Bits w) :
    Fin (CHVFullSpaceNode.dim P) ↪ Fin (2^(p+k+w)) where
  toFun i := basis _ (frame dim ((layout P).symm i).1 (code ((layout P).symm i).2) h)
  inj' _ _ eq := by
    obtain ⟨a,b,_⟩ := frame_injective dim ((basis _).injective eq)
    exact (layout P).symm.injective (Prod.ext a (code.injective b))

structure Setup (P : Bits w → Program (Option (Bool × Q)) d) (p k : ℕ) where
  dim : d = 2^p
  code : Workspace P ↪ Bits k
  nil : code none = fun _ => false
  reply : Fin k
  bit : ∀ s, code s reply = binary P s
  tag : Fin k
  marked : ∀ s, code s tag = s.isSome
  init : Steps (p+k+w)
  prepared : ∀ h, run init * insert (blank dim k h) =
    insert (data (P := P) dim code h) * (gate P h * initRegister P)

variable (S : Setup P p k)

def port (h : Bits w) : Fin (CHVFullSpaceNode.dim P) ↪ Fin (2^(p+k+w+2)) :=
  (data (P := P) S.dim S.code h).trans (OpeningNativeControl.encoding false)

theorem port_apply (h : Bits w) (i : Fin (CHVFullSpaceNode.dim P)) :
    port S h i = basis _ (Fin.append
      (frame S.dim ((layout P).symm i).1 (S.code ((layout P).symm i).2) h)
      (fun _ : Fin 2 => false)) := by
  simp only [port,Function.Embedding.trans_apply,data,Function.Embedding.coeFn_mk,
    OpeningNativeControl.encoding_at]
  apply congrArg (basis _)
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact OpeningNativeControl.bits_data ..
  · simp [OpeningNativeControl.bits]

end
end OwfCommit.RowOperatorSpec
