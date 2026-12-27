import OwfCommit.Opening.OpeningCommonLayoutPadding
import OwfCommit.Binding.NativeSenderEncoding

/-! Retain extra private qubits between the graph prover register and its measured environment. Every measurement has the original Kraus matrix on the zero-spectator subspace. -/
namespace OwfCommit.ArgumentImplementationPad

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open SharedOpening (Word)
open CHVStartupWirePadding (pairBasis)
open CHVStartupRoutingWires (routeWord run_route_entry)
open GateStream (Block)
open ProverInstruments (State Action)
open NativeSenderEncoding (ActionCode state)
open MeasuredGateError (kraus)
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

open private OwfCommit.NativeResponseSectors.multiply_insert OwfCommit.NativeResponseSectors.insert_gram
  OwfCommit.NativeResponseSectors.insert_mul_entry OwfCommit.NativeResponseSectors.insert_mul_outside
  from OwfCommit.Extraction.NativeResponseSectors
open private OwfCommit.OpeningCommonLayoutPadding.inner_product
  OwfCommit.OpeningCommonLayoutPadding.castWord_entry
  OwfCommit.OpeningCommonLayoutPadding.castWord from OwfCommit.Opening.OpeningCommonLayoutPadding
open private OwfCommit.OutputChannel.discardKraus from OwfCommit.Quantum.OutputChannel

variable {p : ℕ} (W : Word (2^p) (2^p)) (k : ℕ)

def original := OwfCommit.OpeningCommonLayoutPadding.castWord (pow_add 2 p W.env).symm W.gates

def block : Block := ⟨p+k+W.env,routeWord p k W.env (original W),[],[]⟩

@[reducible] def widen : Word (2^(p+k)) (2^(p+k)) where
  env := W.env
  blank := ⟨fun i => finProdFinEquiv (i,0),fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)⟩
  gates := OwfCommit.OpeningCommonLayoutPadding.castWord (pow_add 2 (p+k) W.env) (block W k).forward

def position (p k : ℕ) : Fin (2^p) ↪ Fin (2^(p+k)) where
  toFun a := pairBasis p k (a,0)
  inj' _ _ h := congrArg Prod.fst ((pairBasis p k).injective h)

noncomputable section

def matrix (p k : ℕ) := ProverResponseLaw.insert (position p k)
theorem iso (p k : ℕ) : (matrix p k)ᴴ * matrix p k = 1 :=
  OwfCommit.NativeResponseSectors.insert_gram _

def extend (p k : ℕ) := state (matrix p k) (iso p k)

private theorem run_cast {d e : ℕ} (h : d=e) (g : List (Step gates d)) (i j : Fin e) :
    run (OwfCommit.OpeningCommonLayoutPadding.castWord h g) i j =
      run g (Fin.cast h.symm i) (Fin.cast h.symm j) := by subst e; rfl

theorem entry (a b : Fin (2^p)) (u v : Fin (2^k)) (s t : Fin (2^W.env)) :
    run (widen W k).gates
      (finProdFinEquiv (pairBasis p k (a,u),s)) (finProdFinEquiv (pairBasis p k (b,v),t)) =
    if u = v then run W.gates (finProdFinEquiv (a,s)) (finProdFinEquiv (b,t)) else 0 := by
  change run (OwfCommit.OpeningCommonLayoutPadding.castWord (pow_add 2 (p+k) W.env)
    (routeWord p k W.env (original W))) _ _ = _
  rw [run_cast,OwfCommit.OpeningCommonLayoutPadding.inner_product,
    OwfCommit.OpeningCommonLayoutPadding.inner_product,run_route_entry,
    ← OwfCommit.OpeningCommonLayoutPadding.inner_product p W.env a s,
    ← OwfCommit.OpeningCommonLayoutPadding.inner_product p W.env b t,
    original,OwfCommit.OpeningCommonLayoutPadding.castWord_entry]

def Correct (W : Word (2^p) (2^p)) := ∀ i, W.blank i = finProdFinEquiv (i,0)

theorem columns (blank : Correct W) (a b : Fin (2^p)) (u v : Fin (2^k)) (s : Fin (2^W.env)) :
    (widen W k).columns (finProdFinEquiv (pairBasis p k (a,u),s)) (pairBasis p k (b,v)) =
      if u = v then W.columns (finProdFinEquiv (a,s)) b else 0 := by
  change (run (widen W k).gates * ProverResponseLaw.insert (widen W k).blank) _ _ =
    if u = v then (run W.gates * ProverResponseLaw.insert W.blank) _ _ else 0
  rw [OwfCommit.NativeResponseSectors.multiply_insert,OwfCommit.NativeResponseSectors.multiply_insert,
    blank b]
  exact entry W k ..

theorem slice {d : ℕ} (A : Word d d) (i : Fin (2^A.env)) (a b : Fin d) :
    kraus d (2^A.env) A.columns i a b = A.columns (finProdFinEquiv (a,i)) b := by
  change (OwfCommit.OutputChannel.discardKraus d (2^A.env) i * A.columns) a b = _
  simp [Matrix.mul_apply,OwfCommit.OutputChannel.discardKraus,ite_mul]

theorem intertwines (blank : Correct W) (s : Fin (2^W.env)) :
    kraus (2^(p+k)) (2^W.env) (widen W k).columns s * matrix p k =
      matrix p k * kraus (2^p) (2^W.env) W.columns s := by
  ext i b : 1
  obtain ⟨⟨a,u⟩,rfl⟩ := (pairBasis p k).surjective i
  rw [matrix,OwfCommit.NativeResponseSectors.multiply_insert,slice (widen W k)]
  change (widen W k).columns (finProdFinEquiv (pairBasis p k (a,u),s)) (pairBasis p k (b,0)) = _
  rw [columns W k blank]
  by_cases h : u = 0
  · subst u
    rw [ite_eq_left rfl]
    exact ((OwfCommit.NativeResponseSectors.insert_mul_entry
      (kraus (2^p) (2^W.env) W.columns s) (position p k) a b).trans (slice W s a b)).symm
  · rw [ite_eq_right h]
    symm
    apply OwfCommit.NativeResponseSectors.insert_mul_outside
    rintro ⟨j,e⟩
    exact h (congrArg Prod.snd ((pairBasis p k).injective e.symm))

def actionCode {C : Type} (blank : Correct W) (labels : Fin (2^W.env) → Option (Message × C)) :
    ActionCode (matrix p k) (iso p k) id (W.record labels) ((widen W k).record labels) :=
  ActionCode.ofKraus (Equiv.refl _) (by
    intro i
    change labels i = (labels i).map (fun (w,c) => (w,id c))
    cases labels i <;> rfl) (fun _ => Equiv.refl _) (fun i _ => intertwines W k blank i)

theorem run_exact {C : Type} (blank : Correct W) (labels : Fin (2^W.env) → Option (Message × C))
    (ρ : State (2^p)) :
    ((widen W k).record labels).run (extend p k ρ) =
      ((W.record labels).run ρ).map (Option.map fun (m,c,σ) => (m,c,extend p k σ)) :=
  (actionCode W k blank labels).run ρ

end
end OwfCommit.ArgumentImplementationPad
