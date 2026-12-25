import V19ScheduleProofPlan
import V19DecodeProofLoad
import V19SelectProofLaw
import V19GateStreamPaddingObservation
import V19OpeningNativeCanonical

/-! Retain the private register and record the environment at the beginning of a fresh slot. -/
namespace OwfCommit.V19CoherentProofPad

open ClassicalInteraction Matrix SimulatorCost V19FiniteGateSet
open V19DecodeProofWalk (Steps)
open V19DecodeProofLoad (instructions gatesOf cast_raw)
open V19CHVStartupWirePadding (pairBasis pairBasis_apply padWord run_pad_entry)
open V19ScheduleProofPlan (pad bytes Plan)
open V19SharedOpening (Word)
open ProverResponseLaw (insert)
open V19CanonicalFlagCoordinates (basis_append_val)
open V19GateStream (rawStep)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19OpeningNativeCanonical.basis_zero from V19OpeningNativeCanonical

open private OwfCommit.V19GateStreamPaddingObservation.run_cast from V19GateStreamPaddingObservation

variable {p d k e s : ℕ}

def zeros (k : ℕ) : Bits k := fun _ => false

@[simp] theorem zero (k : ℕ) : basis k (zeros k) = 0 := OwfCommit.V19OpeningNativeCanonical.basis_zero k

@[simp] theorem unzero (k : ℕ) : (basis k).symm 0 = zeros k := (basis k).symm_apply_eq.mpr (zero k).symm

theorem add_zero (k s : ℕ) : pairBasis k s (0,0) = 0 := by
  apply Fin.ext
  rw [pairBasis_apply,basis_append_val,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  simp

theorem pad_eq (v : Bits e) (s : ℕ) :
    pad (e+s) v = Fin.append v (zeros s) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left,pad,dite_eq_left (show (Fin.castAdd s j).val < e from j.isLt)]
    rfl
  · rw [Fin.append_right,pad,dite_eq_right (by simp)]
    rfl

theorem pad_index (i : Fin (2^e)) (s : ℕ) :
    basis (e+s) (pad (e+s) ((basis e).symm i)) = pairBasis e s (i,0) := by
  rw [pad_eq,pairBasis_apply,unzero]

theorem pad_injective (h : e ≤ k) : Function.Injective (pad (e := e) k) := by
  intro a b eq
  exact (V19ScheduleProofPlan.pad_read h a).symm.trans ((congrArg (pad e) eq).trans
    (V19ScheduleProofPlan.pad_read h b))

def memory (dim : 2^p = d) (i : Fin d) : Bits p := (basis p).symm (Fin.cast dim.symm i)

def port (dim : 2^p = d) (v : Bits k) : Fin d ↪ Fin (2^(p+k)) where
  toFun i := pairBasis p k (Fin.cast dim.symm i,basis k v)
  inj' := by
    intro i j eq
    exact Fin.ext (congrArg (fun z => z.1.val) ((pairBasis p k).injective eq))

theorem port_basis (dim : 2^p = d) (i : Fin d) (v : Bits k) :
    port dim v i = basis _ (Fin.append (memory dim i) v) := by
  simp [port,memory]

theorem port_inj {dim : 2^p = d} {x y : Bits k} {i j : Fin d}
    (eq : port dim x i = port dim y j) : x = y ∧ i = j := by
  have h := (pairBasis p k).injective eq
  exact ⟨(basis k).injective (congrArg Prod.snd h),Fin.ext (congrArg (fun z => z.1.val) h)⟩

theorem ports (dim : 2^p = d) (b : Fin (2^(p+k))) : ∃ v : Bits k, ∃ i, b = port dim v i := by
  obtain ⟨⟨x,y⟩,rfl⟩ := (pairBasis p k).surjective b
  exact ⟨(basis k).symm y,Fin.cast dim x,by simp [port]⟩

def widen (dim : 2^p = d) (W : Word d d) (h : W.env ≤ k) : Steps (p+k) :=
  let inEq : d*2^W.env = 2^(p+W.env) := by rw [pow_add,dim]
  let outEq : 2^(p+W.env+(k-W.env)) = 2^(p+k) := by rw [Nat.add_assoc,Nat.add_sub_of_le h]
  (outEq ▸ padWord (k-W.env) (inEq ▸ W.gates : List (Step gates (2^(p+W.env)))) : List (Step gates (2^(p+k))))

theorem widened_code (dim : 2^p = d) (W : Word d d) (h : W.env ≤ k) :
    (widen dim W h).map rawStep = instructions W := by
  let e : d*2^W.env = 2^(p+W.env) := by rw [pow_add,dim]
  let z : 2^(p+W.env+(k-W.env)) = 2^(p+k) := by rw [Nat.add_assoc,Nat.add_sub_of_le h]
  let word := (e ▸ W.gates : List (Step gates (2^(p+W.env))))
  refine (cast_raw z (padWord (k-W.env) word)).trans ?_
  change (padWord (k-W.env) word).map rawStep = _
  rw [V19GateStreamPaddingBytecode.rawWord_pad]
  exact cast_raw e W.gates

theorem cast_nested (dim : 2^p = d) (i : Fin d) (j : Fin (2^e)) (w : Fin (2^s))
    (z : 2^(p+e+s) = 2^(p+(e+s))) :
    Fin.cast z (pairBasis (p+e) s (pairBasis p e (Fin.cast dim.symm i,j),w)) =
      pairBasis p (e+s) (Fin.cast dim.symm i,pairBasis e s (j,w)) := by
  apply Fin.ext
  simp only [Fin.val_cast,pairBasis_apply,basis_append_val,Equiv.apply_symm_apply,pow_add]
  ring

abbrev slice (W : Word d d) (i : Fin (2^W.env)) := V19MeasuredGateError.kraus d (2^W.env) W.columns i

theorem entry (dim : 2^p = d) (W : Word d d) (blank : ∀ j, W.blank j = finProdFinEquiv (j,0))
    (s : ℕ) (i j : Fin d) (a : Fin (2^W.env)) (w : Fin (2^s)) :
    run (widen dim W (show W.env ≤ W.env+s by omega))
      (pairBasis p (W.env+s) (Fin.cast dim.symm i,pairBasis W.env s (a,w)))
      (port dim (zeros (W.env+s)) j) =
      if w = 0 then slice W a i j else 0 := by
  let e : d*2^W.env = 2^(p+W.env) := by rw [pow_add,dim]
  let z : 2^(p+W.env+s) = 2^(p+(W.env+s)) := by rw [Nat.add_assoc]
  have same : widen dim W (show W.env ≤ W.env+s by omega) =
      (z ▸ padWord s (e ▸ W.gates : List (Step gates (2^(p+W.env)))) : List (Step gates (2^(p+(W.env+s))))) := by
    have aux (t : ℕ) (h : t = s) (e' : 2^(p+W.env+t) = 2^(p+(W.env+s))) :
        (e' ▸ padWord t (e ▸ W.gates : List (Step gates (2^(p+W.env)))) :
          List (Step gates (2^(p+(W.env+s))))) =
        (z ▸ padWord s (e ▸ W.gates : List (Step gates (2^(p+W.env)))) :
          List (Step gates (2^(p+(W.env+s))))) := by subst t; rfl
    exact aux _ (Nat.add_sub_cancel_left _ _) (by rw [Nat.add_assoc,Nat.add_sub_cancel_left])
  have ini : port dim (zeros (W.env+s)) j =
      Fin.cast z (pairBasis (p+W.env) s (pairBasis p W.env (Fin.cast dim.symm j,0),0)) := by
    rw [cast_nested dim,add_zero]
    simp [port]
  rw [same,ini,← cast_nested dim i a w z,OwfCommit.V19GateStreamPaddingObservation.run_cast,run_pad_entry]
  have here (x : Fin d) (b : Fin (2^W.env)) :
      pairBasis p W.env (Fin.cast dim.symm x,b) = Fin.cast e (finProdFinEquiv (x,b)) := by
    apply Fin.ext
    rw [pairBasis_apply,basis_append_val,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    change x.val * 2^W.env + b.val = b.val + 2^W.env*x.val
    ring
  rw [here,here,OwfCommit.V19GateStreamPaddingObservation.run_cast,slice,V19AdaptiveVerifierBranch.wordKraus_entry,blank]

end

end OwfCommit.V19CoherentProofPad
