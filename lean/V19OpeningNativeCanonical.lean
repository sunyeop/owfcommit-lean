import V19OpeningNativeSourceCall
import V19CanonicalFlagCoordinates

/-! On a canonical answer workspace, exchange the two enable sectors
precisely at the initialized environment and scratch bases. -/
namespace OwfCommit.V19OpeningNativeCanonical

open ClassicalInteraction Matrix SimulatorCost V19FiniteGateSet
open V19OpeningNativeControl (bits dataWire enableWire scratchWire)
open V19OpeningNativeExchange (Layout move selected)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open private OwfCommit.V19OpeningNativeControl.data_ne_enable OwfCommit.V19OpeningNativeControl.data_ne_scratch
  OwfCommit.V19OpeningNativeControl.enable_ne_scratch from V19OpeningNativeControl
open private OwfCommit.V19CanonicalFlagCoordinates.basis_succ from V19CanonicalFlagCoordinates
open private OwfCommit.V19OpeningNativeSourceCall.sector OwfCommit.V19OpeningNativeSourceCall.sizeEq
  from V19OpeningNativeSourceCall

private abbrev memWire {p : ℕ} (e : ℕ) (i : Fin p) : Fin (p+e+2) := dataWire (Fin.castAdd e i)
private abbrev envWire {e : ℕ} (p : ℕ) (i : Fin e) : Fin (p+e+2) := dataWire (Fin.natAdd p i)

def controls (p e : ℕ) : List (Fin (p+e+2)) := scratchWire (p+e) :: (List.finRange e).map (envWire p)
def spare {p : ℕ} (e : ℕ) (positive : 0 < p) : Fin (p+e+2) := memWire e ⟨0,positive⟩

private theorem mem_ne_env {p e : ℕ} (i : Fin p) (j : Fin e) : memWire e i ≠ envWire p j := by
  intro eq
  have h := congrArg Fin.val eq
  change i.val = p+j.val at h
  omega

theorem distinct {p : ℕ} (e : ℕ) (positive : 0 < p) :
    (enableWire (p+e)::spare e positive::controls p e).Nodup := by
  have injective : Function.Injective (envWire (e := e) p) := by
    intro i j eq
    have h := congrArg Fin.val eq
    change p+i.val = p+j.val at h
    exact Fin.ext (Nat.add_left_cancel h)
  have sc (i : Fin e) : scratchWire (p+e) ≠ envWire p i :=
    (OwfCommit.V19OpeningNativeControl.data_ne_scratch _).symm
  have s (i : Fin e) : spare e positive ≠ envWire p i := mem_ne_env _ i
  refine .cons ?_ (.cons ?_ (.cons ?_ ((List.nodup_finRange e).map injective)))
  · simp [controls,List.mem_map,spare,(OwfCommit.V19OpeningNativeControl.data_ne_enable _).symm,
      OwfCommit.V19OpeningNativeControl.enable_ne_scratch]
  · intro inside
    rcases List.mem_cons.mp inside with eq | rest
    · exact OwfCommit.V19OpeningNativeControl.data_ne_scratch _ eq
    · obtain ⟨j,_,eq⟩ := List.mem_map.mp rest
      exact s j eq.symm
  · simp [List.mem_map,sc,Ne.symm]

private theorem selected_iff {p e : ℕ} (x : Bits (p+e+2)) :
    selected (controls p e) (fun _ => false) x = true ↔
      x (scratchWire (p+e)) = false ∧ ∀ i : Fin e, x (envWire p i) = false := by
  simp [selected,controls,List.all_map,List.all_eq_true]

private def blankBits {p e : ℕ} (enabled : Bool) (j : Fin (2^p)) : Bits (p+e+2) :=
  bits enabled (Fin.append ((basis p).symm j) (fun _ : Fin e => false))

@[simp] private theorem blank_mem {p e : ℕ} (enabled : Bool) (j : Fin (2^p)) (i : Fin p) :
    blankBits (e := e) enabled j (memWire e i) = (basis p).symm j i := by
  rw [blankBits,V19OpeningNativeControl.bits_data,Fin.append_left]

@[simp] private theorem blank_env {p e : ℕ} (enabled : Bool) (j : Fin (2^p)) (i : Fin e) :
    blankBits (e := e) enabled j (envWire p i) = false := by
  rw [blankBits,V19OpeningNativeControl.bits_data,Fin.append_right]

/-- Both placements retain the private data, with their selected enable bit
and every environment and scratch wire initialized to zero. -/
def blank {p e : ℕ} (enabled : Bool) : Fin (2^p) ↪ Fin (2^(p+e+2)) where
  toFun j := basis (p+e+2) (blankBits enabled j)
  inj' i j eq := by
    have h := (basis (p+e+2)).injective eq
    apply (basis p).symm.injective
    funext k
    simpa using congrFun h (memWire e k)

private theorem move_blank {p e : ℕ} (enabled : Bool) (u : Fin (2^p)) :
    move (controls p e) (fun _ => false) (enableWire (p+e)) (blankBits enabled u) = blankBits (!enabled) u := by
  have hit : selected (controls p e) (fun _ => false) (blankBits enabled u) = true :=
    (selected_iff _).2 ⟨by simp [blankBits],by simp⟩
  funext i
  refine Fin.addCases (fun j => ?_) (fun j : Fin 2 => ?_) i
  · rw [move,Function.update_of_ne (OwfCommit.V19OpeningNativeControl.data_ne_enable j)]
    simp [blankBits]
  · fin_cases j
    · change move _ _ _ _ (enableWire (p+e)) = blankBits _ _ (enableWire (p+e))
      rw [move,Function.update_self,hit]
      simp [blankBits]
    · change move _ _ _ _ (scratchWire (p+e)) = blankBits _ _ (scratchWire (p+e))
      rw [move,Function.update_of_ne (OwfCommit.V19OpeningNativeControl.enable_ne_scratch _).symm]
      simp [blankBits]

private theorem blank_of_selected {p e : ℕ} (x : Bits (p+e+2))
    (hit : selected (controls p e) (fun _ => false) x = true) :
    x = blankBits (x (enableWire (p+e))) (basis p (fun i => x (memWire e i))) := by
  have zero := (selected_iff x).1 hit
  funext i
  refine Fin.addCases (fun j => ?_) (fun j : Fin 2 => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp [blank_mem]
    · rw [blank_env]
      exact zero.2 k
  · fin_cases j
    · change x (enableWire (p+e)) = blankBits _ _ (enableWire (p+e))
      simp [blankBits]
    · change x (scratchWire (p+e)) = blankBits _ _ (scratchWire (p+e))
      simpa [blankBits] using zero.1

/-- The canonical all-zero pattern covers exactly the two initialized
placements. On other basis states the exchange is the identity. -/
def layout (p e : ℕ) : Layout (d := 2^p) (controls p e) (fun _ => false) (enableWire (p+e)) where
  input := blank false
  blank := blank true
  apart i j eq := by
    have h := congrFun ((basis (p+e+2)).injective eq) (enableWire (p+e))
    simp [blankBits] at h
  send i := by simp only [blank,Function.Embedding.coeFn_mk,Equiv.symm_apply_apply,move_blank]; rfl
  receive i := by simp only [blank,Function.Embedding.coeFn_mk,Equiv.symm_apply_apply,move_blank]; rfl
  cover j hit := by
    let x := (basis (p+e+2)).symm j
    let u := basis p (fun i => x (memWire e i))
    have h := blank_of_selected x hit
    have atj : basis (p+e+2) x = j := (basis (p+e+2)).apply_symm_apply _
    cases hx : x (enableWire (p+e))
    · exact Or.inl ⟨u,(congrArg (basis (p+e+2)) (by simpa only [hx] using h.symm)).trans atj⟩
    · exact Or.inr ⟨u,(congrArg (basis (p+e+2)) (by simpa only [hx] using h.symm)).trans atj⟩

private theorem basis_zero (e : ℕ) : basis e (fun _ => false) = 0 := by
  apply Fin.ext
  induction e with
  | zero => exact Nat.le_zero.mp (Nat.lt_succ_iff.mp (basis 0 _).isLt)
  | succ e ih =>
    rw [OwfCommit.V19CanonicalFlagCoordinates.basis_succ]
    change (basis e (fun _ => false)).val + 2^e * (if false = true then 1 else 0) = 0
    simp [ih]

open V19SharedOpening (Word)

theorem blank_eq {p : ℕ} (W : Word (2^p) (2^p)) (canonical : ∀ j, W.blank j = finProdFinEquiv (j,0))
    (enabled : Bool) : blank (e := W.env) enabled = W.blank.trans (V19OpeningNativeSourceCall.live W enabled) := by
  apply Function.Embedding.ext
  intro j
  change basis (p+W.env+2) (blankBits enabled j) = V19OpeningNativeSourceCall.live W enabled (W.blank j)
  rw [canonical]
  unfold V19OpeningNativeSourceCall.live OwfCommit.V19OpeningNativeSourceCall.sector
  have address : (finCongr (OwfCommit.V19OpeningNativeSourceCall.sizeEq W)) (finProdFinEquiv (j,0)) =
      basis (p+W.env) (Fin.append ((basis p).symm j) (fun _ : Fin W.env => false)) := by
    apply Fin.ext
    rw [V19CanonicalFlagCoordinates.basis_append_val,Equiv.apply_symm_apply,basis_zero]
    change 0+2^W.env*j.val = j.val*2^W.env+0
    simp [Nat.mul_comm]
  change _ = V19OpeningNativeControl.encoding enabled ((finCongr _) (finProdFinEquiv (j,0)))
  rw [address,V19OpeningNativeControl.encoding_at]
  rfl

def word {p : ℕ} (positive : 0 < p) (W : Word (2^p) (2^p)) :
    V19OpeningControlledGate.Word (p+W.env+2) :=
  V19OpeningNativeExchange.reflection (controls p W.env) (fun _ => false) (enableWire (p+W.env))
    (spare W.env positive) (distinct W.env positive) (V19OpeningNativeSourceCall.word W)

def raw {p : ℕ} (positive : 0 < p) (W : Word (2^p) (2^p)) : List RawStep :=
  V19OpeningNativeExchange.reflectionRaw (controls p W.env) (fun _ => false) (enableWire (p+W.env))
    (spare W.env positive) (distinct W.env positive) (V19OpeningNativeSourceCall.word W)

@[simp] theorem decode_raw {p : ℕ} (positive : 0 < p) (W : Word (2^p) (2^p)) :
    (raw positive W).mapM (decodeStep (p+W.env+2)) = some (word positive W) :=
  V19OpeningNativeExchange.decode_reflectionRaw ..

theorem word_length {p : ℕ} (positive : 0 < p) (W : Word (2^p) (2^p)) :
    (word positive W).length ≤ 128*W.gates.length + 2*(W.env+1) + (W.env+2)^3 := by
  have call := V19OpeningNativeSourceCall.word_length W
  have reflect := V19OpeningNativeExchange.reflection_length (controls p W.env) (fun _ => false)
    (enableWire (p+W.env)) (spare W.env positive) (distinct W.env positive) (V19OpeningNativeSourceCall.word W)
  change (word positive W).length ≤ _ at reflect
  have count : (controls p W.env).length = W.env+1 := by simp [controls]
  rw [count] at reflect
  have power : (W.env+1+1)^3 = (W.env+2)^3 := rfl
  rw [power] at reflect
  omega

noncomputable section

/-- The measured answer word, its physical inverse, and the canonical
blank exchange give the whole controlled reflection in the fixed alphabet. -/
theorem reflection_exact {p : ℕ} (positive : 0 < p) (W : Word (2^p) (2^p))
    (canonical : ∀ j, W.blank j = finProdFinEquiv (j,0)) :
    run (word positive W) =
    V19ResponseReflection.matrix
      (ProverResponseLaw.insert (W.blank.trans (V19OpeningNativeSourceCall.live W false)))
      (ProverResponseLaw.insert (V19OpeningNativeSourceCall.live W true) * W.columns) :=
  V19OpeningNativeSourceCall.reflection_on_blank W _ _ _ _ _ (layout p W.env)
    (blank_eq W canonical false) (blank_eq W canonical true)

open ArgumentReduction V19SharedOpeningProgram

/-- The original adaptive answer query always initializes the canonical
blank, so this specialization needs only a nonempty private register. -/
theorem adaptive_reflection {R : Relation} (A : Program R) (n p : ℕ) (positive : 0 < p)
    (row : V19NPReachableRows.Row Message) (b : Bool) :
    let W := (adaptivePhysical A.toHardware n (2^p) (Query.answer n row b)).1
    run (word positive W) = V19ResponseReflection.matrix
      (ProverResponseLaw.insert (W.blank.trans (V19OpeningNativeSourceCall.live W false)))
      (ProverResponseLaw.insert (V19OpeningNativeSourceCall.live W true) * W.columns) :=
  reflection_exact positive _ (V19OpeningSourceResponse.adaptivePhysical_blank _ _ _ _)

end
end OwfCommit.V19OpeningNativeCanonical
