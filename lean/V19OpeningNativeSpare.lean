import V19OpeningNativeCanonical
import V19CHVStartupWirePadding

/-! The one-dimensional private register borrows a separate spectator wire.
The addressed answer acts identically in both spectator sectors. -/
namespace OwfCommit.V19OpeningNativeSpare

open ArgumentReduction ClassicalInteraction Matrix SimulatorCost V19FiniteGateSet V19SharedOpeningProgram
open V19CHVStartupWirePadding (pairBasis padWord)
open V19OpeningNativeControl (bits dataWire enableWire scratchWire encoding)
open V19OpeningNativeExchange (Layout move selected)
open V19SharedOpening (Word)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

open private OwfCommit.V19OpeningNativeControl.data_ne_enable OwfCommit.V19OpeningNativeControl.data_ne_scratch
  OwfCommit.V19OpeningNativeControl.enable_ne_scratch from V19OpeningNativeControl
open private OwfCommit.V19OpeningNativeCanonical.basis_zero from V19OpeningNativeCanonical
open private OwfCommit.V19OpeningNativeSourceCall.resized OwfCommit.V19OpeningNativeSourceCall.resized_length
  from V19OpeningNativeSourceCall
open private OwfCommit.V19GateStream.validate_word_raw from V19GateStream

private abbrev envWire {e : ℕ} (i : Fin e) : Fin (e+1+2) := dataWire (Fin.castAdd 1 i)

def spare (e : ℕ) : Fin (e+1+2) := dataWire (Fin.natAdd e (0 : Fin 1))

def controls (e : ℕ) : List (Fin (e+1+2)) := scratchWire (e+1) :: (List.finRange e).map envWire

theorem distinct (e : ℕ) : (enableWire (e+1)::spare e::controls e).Nodup := by
  have injective : Function.Injective (@envWire e) := fun _ _ eq =>
    Fin.ext (congrArg (fun k : Fin (e+1+2) => k.val) eq)
  have sc (i : Fin e) : scratchWire (e+1) ≠ envWire i :=
    (OwfCommit.V19OpeningNativeControl.data_ne_scratch _).symm
  refine .cons ?_ (.cons ?_ (.cons ?_ ((List.nodup_finRange e).map injective)))
  · simp [controls,List.mem_map,spare,(OwfCommit.V19OpeningNativeControl.data_ne_enable _).symm,
      OwfCommit.V19OpeningNativeControl.enable_ne_scratch]
  · intro inside
    rcases List.mem_cons.mp inside with eq | rest
    · exact OwfCommit.V19OpeningNativeControl.data_ne_scratch _ eq
    · obtain ⟨j,_,eq⟩ := List.mem_map.mp rest
      have h := congrArg Fin.val eq
      change j.val = e+0 at h
      omega
  · simp [List.mem_map,sc,Ne.symm]

private theorem selected_iff {e : ℕ} (x : Bits (e+1+2)) :
    selected (controls e) (fun _ => false) x = true ↔
      x (scratchWire (e+1)) = false ∧ ∀ i : Fin e, x (envWire i) = false := by
  simp [selected,controls,List.all_map,List.all_eq_true]

private def blankBits {e : ℕ} (enabled : Bool) (u : Fin 2) : Bits (e+1+2) :=
  bits enabled (Fin.append (fun _ : Fin e => false) ((basis 1).symm u))

@[simp] private theorem blank_env {e : ℕ} (enabled : Bool) (u : Fin 2) (i : Fin e) :
    blankBits (e := e) enabled u (envWire i) = false := by
  rw [blankBits,V19OpeningNativeControl.bits_data,Fin.append_left]

@[simp] private theorem blank_spare {e : ℕ} (enabled : Bool) (u : Fin 2) :
    blankBits enabled u (spare e) = (basis 1).symm u 0 := by
  rw [blankBits,spare,V19OpeningNativeControl.bits_data,Fin.append_right]

private def pairCoord (e : ℕ) (u : Fin 2) : Fin (2^e) ↪ Fin (2^(e+1)) :=
  ⟨fun j => pairBasis e 1 (j,u),fun _ _ eq => congrArg Prod.fst ((pairBasis e 1).injective eq)⟩

/-- The complete slice for one value of the spectator, including every
environment column and the fixed enable and scratch values. -/
def rail (e : ℕ) (enabled : Bool) (u : Fin 2) : Fin (2^e) ↪ Fin (2^(e+1+2)) :=
  (pairCoord e u).trans (encoding enabled)

private def blank (e : ℕ) (enabled : Bool) : Fin 2 ↪ Fin (2^(e+1+2)) where
  toFun u := basis (e+1+2) (blankBits enabled u)
  inj' a b eq := by
    have h := congrFun ((basis (e+1+2)).injective eq) (spare e)
    apply (basis 1).symm.injective
    funext i
    have only : i = 0 := Subsingleton.elim _ _
    simpa [only] using h

private theorem blank_rail (e : ℕ) (enabled : Bool) (u : Fin 2) : blank e enabled u = rail e enabled u 0 := by
  change basis _ (blankBits enabled u) = encoding enabled (pairBasis e 1 (0,u))
  rw [V19CHVStartupWirePadding.pairBasis_apply,V19OpeningNativeControl.encoding_at,
    ← OwfCommit.V19OpeningNativeCanonical.basis_zero e,Equiv.symm_apply_apply]
  rfl

private theorem move_blank {e : ℕ} (enabled : Bool) (u : Fin 2) :
    move (controls e) (fun _ => false) (enableWire (e+1)) (blankBits enabled u) = blankBits (!enabled) u := by
  have hit : selected (controls e) (fun _ => false) (blankBits enabled u) = true :=
    (selected_iff _).2 ⟨by simp [blankBits],by simp⟩
  funext i
  refine Fin.addCases (fun j => ?_) (fun j : Fin 2 => ?_) i
  · rw [move,Function.update_of_ne (OwfCommit.V19OpeningNativeControl.data_ne_enable j)]
    simp [blankBits]
  · fin_cases j
    · change move _ _ _ _ (enableWire (e+1)) = blankBits _ _ (enableWire (e+1))
      rw [move,Function.update_self,hit]
      simp [blankBits]
    · change move _ _ _ _ (scratchWire (e+1)) = blankBits _ _ (scratchWire (e+1))
      rw [move,Function.update_of_ne (OwfCommit.V19OpeningNativeControl.enable_ne_scratch _).symm]
      simp [blankBits]

private theorem blank_of_selected {e : ℕ} (x : Bits (e+1+2))
    (hit : selected (controls e) (fun _ => false) x = true) :
    x = blankBits (x (enableWire (e+1))) (basis 1 (fun _ => x (spare e))) := by
  have zero := (selected_iff x).1 hit
  funext i
  refine Fin.addCases (fun j => ?_) (fun j : Fin 2 => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · rw [blank_env]
      exact zero.2 k
    · have only : k = 0 := Subsingleton.elim _ _
      subst k
      change x (spare e) = blankBits _ _ (spare e)
      rw [blank_spare,Equiv.symm_apply_apply]
  · fin_cases j
    · change x (enableWire (e+1)) = blankBits _ _ (enableWire (e+1))
      simp [blankBits]
    · change x (scratchWire (e+1)) = blankBits _ _ (scratchWire (e+1))
      simpa [blankBits] using zero.1

/-- The exchange pattern checks environment and scratch zero and leaves
the newly supplied spectator unchanged for both of its input values. -/
def layout (e : ℕ) : Layout (d := 2) (controls e) (fun _ => false) (enableWire (e+1)) where
  input := blank e false
  blank := blank e true
  apart i j eq := by
    have h := congrFun ((basis (e+1+2)).injective eq) (enableWire (e+1))
    simp [blankBits] at h
  send i := by simp only [blank,Function.Embedding.coeFn_mk,Equiv.symm_apply_apply,move_blank]; rfl
  receive i := by simp only [blank,Function.Embedding.coeFn_mk,Equiv.symm_apply_apply,move_blank]; rfl
  cover j hit := by
    let x := (basis (e+1+2)).symm j
    let u := basis 1 (fun _ => x (spare e))
    have h := blank_of_selected x hit
    have atj : basis (e+1+2) x = j := (basis (e+1+2)).apply_symm_apply _
    cases hx : x (enableWire (e+1))
    · exact Or.inl ⟨u,(congrArg (basis (e+1+2)) (by simpa only [hx] using h.symm)).trans atj⟩
    · exact Or.inr ⟨u,(congrArg (basis (e+1+2)) (by simpa only [hx] using h.symm)).trans atj⟩

private theorem sizeEq (W : Word 1 1) : 1*2^W.env = 2^W.env := Nat.one_mul _

private def source (W : Word 1 1) : V19OpeningControlledGate.Word W.env :=
  OwfCommit.V19OpeningNativeSourceCall.resized (sizeEq W) W.gates

def call (W : Word 1 1) : V19OpeningControlledGate.Word (W.env+1+2) :=
  V19OpeningNativeControl.word (padWord 1 (source W))

def word (W : Word 1 1) : V19OpeningControlledGate.Word (W.env+1+2) :=
  V19OpeningNativeExchange.reflection (controls W.env) (fun _ => false) (enableWire (W.env+1))
    (spare W.env) (distinct W.env) (call W)

def raw (W : Word 1 1) : List RawStep := (word W).map V19GateStream.rawStep

@[simp] theorem decode_raw (W : Word 1 1) : (raw W).mapM (decodeStep (W.env+1+2)) = some (word W) :=
  OwfCommit.V19GateStream.validate_word_raw _

theorem word_length (W : Word 1 1) : (word W).length ≤ 128*W.gates.length+2*(W.env+1)+(W.env+2)^3 := by
  have eq : (source W).length = W.gates.length :=
    OwfCommit.V19OpeningNativeSourceCall.resized_length (sizeEq W) W.gates
  have count : (controls W.env).length = W.env+1 := by simp [controls]
  have callBound := V19OpeningNativeControl.word_length (padWord 1 (source W))
  rw [V19CHVStartupWirePadding.padWord_length,eq] at callBound
  have reflBound := V19OpeningNativeExchange.reflection_length (controls W.env) (fun _ => false)
    (enableWire (W.env+1)) (spare W.env) (distinct W.env) (call W)
  rw [count] at reflBound
  change (word W).length ≤ 2*(call W).length+2*(W.env+1)+(W.env+2)^3 at reflBound
  exact reflBound.trans (by change (call W).length ≤ _ at callBound; omega)

noncomputable section
open scoped Classical

open private OwfCommit.V19NPLocalResponse.insert_comp from V19NPLocalResponse
open private OwfCommit.NativeResponseSectors.multiply_insert OwfCommit.NativeResponseSectors.insert_mul_entry
  OwfCommit.NativeResponseSectors.insert_mul_outside from NativeResponseSectors

private theorem pad_intertwines {e : ℕ} (c : V19OpeningControlledGate.Word e) (u : Fin 2) :
    run (padWord 1 c) * ProverResponseLaw.insert (pairCoord e u) =
      ProverResponseLaw.insert (pairCoord e u) * run c := by
  ext i j : 1
  obtain ⟨⟨a,v⟩,rfl⟩ := (pairBasis e 1).surjective i
  rw [OwfCommit.NativeResponseSectors.multiply_insert]
  change run (padWord 1 c) (pairBasis e 1 (a,v)) (pairBasis e 1 (j,u)) = _
  rw [V19CHVStartupWirePadding.run_pad_entry]
  by_cases h : v = u
  · subst v
    rw [ite_eq_left rfl]
    exact (OwfCommit.NativeResponseSectors.insert_mul_entry (run c) (pairCoord e u) a j).symm
  · rw [ite_eq_right h,OwfCommit.NativeResponseSectors.insert_mul_outside]
    rintro ⟨k,same⟩
    exact h (congrArg Prod.snd ((pairBasis e 1).injective same)).symm

private theorem addressed_rail {e : ℕ} (c : V19OpeningControlledGate.Word e) (b : Bool) (u : Fin 2) :
    run (V19OpeningNativeControl.word (padWord 1 c)) * ProverResponseLaw.insert (rail e b u) =
      ProverResponseLaw.insert (rail e b u) * (if b then run c else 1) := by
  unfold rail
  rw [← OwfCommit.V19NPLocalResponse.insert_comp,← Matrix.mul_assoc,V19OpeningNativeControl.initialized,
    Matrix.mul_assoc]
  cases b
  · simp
  · rw [ite_eq_left rfl,pad_intertwines,Matrix.mul_assoc]
    rfl

/-- Relabel the original product coordinates into a clean-scratch rail.
The original environment is preserved in the source ordering. -/
def live (W : Word 1 1) (b : Bool) (u : Fin 2) : Fin (1*2^W.env) ↪ Fin (2^(W.env+1+2)) :=
  (finCongr (sizeEq W)).toEmbedding.trans (rail W.env b u)

private theorem resized_rail {a e : ℕ} (same : a = 2^e) (c : List (Step gates a)) (b : Bool) (u : Fin 2) :
    let E := ProverResponseLaw.insert ((finCongr same).toEmbedding.trans (rail e b u))
    run (V19OpeningNativeControl.word (padWord 1 (OwfCommit.V19OpeningNativeSourceCall.resized same c))) * E =
      E * (if b then run c else 1) := by
  subst a
  exact addressed_rail c b u

/-- On the full environment space and either spectator value, the active
call is the original operator and the inactive call is the identity. -/
theorem call_rail (W : Word 1 1) (b : Bool) (u : Fin 2) :
    run (call W) * ProverResponseLaw.insert (live W b u) =
      ProverResponseLaw.insert (live W b u) * (if b then run W.gates else 1) :=
  resized_rail (sizeEq W) W.gates b u

theorem call_on_blank (W : Word 1 1) (b : Bool) (u : Fin 2) :
    run (call W) * ProverResponseLaw.insert (W.blank.trans (live W b u)) =
      if b then ProverResponseLaw.insert (live W b u) * W.columns
      else ProverResponseLaw.insert (W.blank.trans (live W b u)) := by
  rw [← OwfCommit.V19NPLocalResponse.insert_comp,← Matrix.mul_assoc,call_rail,Matrix.mul_assoc]
  cases b
  · simp
  · rfl

/-- These two columns are the same original measured-answer column, placed
in each of the two disjoint spectator sectors. -/
def response (W : Word 1 1) : Matrix (Fin (2^(W.env+1+2))) (Fin 2) ℂ :=
  Matrix.of fun i u => (ProverResponseLaw.insert (live W true u) * W.columns) i 0

private theorem placement (W : Word 1 1) (zero : W.blank 0 = finProdFinEquiv (0,0))
    (b : Bool) (u : Fin 2) : blank W.env b u = live W b u (W.blank 0) := by
  rw [blank_rail,zero]
  change rail W.env b u 0 = rail W.env b u ((finCongr (sizeEq W)) (finProdFinEquiv (0,0)))
  apply congrArg (fun j : Fin (2^W.env) => rail W.env b u j)
  apply Fin.ext
  rfl

private theorem call_layout (W : Word 1 1) (zero : W.blank 0 = finProdFinEquiv (0,0)) (b : Bool) :
    run (call W) * ProverResponseLaw.insert (blank W.env b) =
      if b then response W else ProverResponseLaw.insert (blank W.env b) := by
  ext i u : 1
  rw [OwfCommit.NativeResponseSectors.multiply_insert,placement W zero]
  have h := congrArg (fun M : Matrix (Fin (2^(W.env+1+2))) (Fin 1) ℂ => M i 0) (call_on_blank W b u)
  cases b
  · change (run (call W) * ProverResponseLaw.insert (W.blank.trans (live W false u))) i 0 = _ at h
    rw [OwfCommit.NativeResponseSectors.multiply_insert] at h
    change _ = ProverResponseLaw.insert (blank W.env false) i u
    simpa [ProverResponseLaw.insert,placement W zero] using h
  · change (run (call W) * ProverResponseLaw.insert (W.blank.trans (live W true u))) i 0 = response W i u at h
    rw [OwfCommit.NativeResponseSectors.multiply_insert] at h
    exact h

/-- The full physical matrix is the response reflection with a spectator
copy of both the input and the exact original coherent answer. -/
theorem reflection_exact (W : Word 1 1) (zero : W.blank 0 = finProdFinEquiv (0,0)) :
    run (word W) = V19ResponseReflection.matrix (ProverResponseLaw.insert (layout W.env).input) (response W) := by
  rw [word,V19OpeningNativeExchange.reflection_exact _ _ _ _ _ (layout W.env)]
  change V19ResponseReflection.matrix (run (call W) * ProverResponseLaw.insert (blank W.env false))
    (run (call W) * ProverResponseLaw.insert (blank W.env true)) = _
  rw [call_layout W zero false,call_layout W zero true]
  rfl

def spectator (e : ℕ) (i : Fin (2^(e+1+2))) : Bool := (basis (e+1+2)).symm i (spare e)

private theorem spectator_live (W : Word 1 1) (b : Bool) (u : Fin 2) (j : Fin (1*2^W.env)) :
    spectator W.env (live W b u j) = (basis 1).symm u 0 := by
  change (basis _).symm (encoding b (pairBasis W.env 1 ((finCongr (sizeEq W)) j,u))) (spare W.env) = _
  rw [V19CHVStartupWirePadding.pairBasis_apply,V19OpeningNativeControl.encoding_at,Equiv.symm_apply_apply,
    spare,V19OpeningNativeControl.bits_data,Fin.append_right]

private theorem spectator_blank (e : ℕ) (b : Bool) (u : Fin 2) :
    spectator e (blank e b u) = (basis 1).symm u 0 := by
  simp [spectator,blank]

/-- No term in the full reflection can move between the two spectator
values. This includes columns outside the initialized scratch subspace. -/
theorem spectator_preserved (W : Word 1 1) (zero : W.blank 0 = finProdFinEquiv (0,0))
    (i j : Fin (2^(W.env+1+2))) (different : spectator W.env i ≠ spectator W.env j) :
    run (word W) i j = 0 := by
  let J := ProverResponseLaw.insert (layout W.env).input
  let B := response W
  have vanishes (k : Fin 2) (a : Fin (2^(W.env+1+2)))
      (ne : spectator W.env a ≠ (basis 1).symm k 0) : (J-B) a k = 0 := by
    have off : a ≠ blank W.env false k := fun same => ne (same ▸ spectator_blank W.env false k)
    have notIn : a ∉ Set.range (live W true k) := by
      rintro ⟨z,rfl⟩
      exact ne (spectator_live W true k z)
    have out := OwfCommit.NativeResponseSectors.insert_mul_outside W.columns (live W true k) a 0 notIn
    change J a k - (ProverResponseLaw.insert (live W true k) * W.columns) a 0 = 0
    change (if a = blank W.env false k then 1 else 0) - _ = _
    simp [off,out]
  have offDiagonal : i ≠ j := fun e => different (congrArg (spectator W.env) e)
  rw [reflection_exact W zero]
  change ((1 : Operator (2^(W.env+1+2))) - (J-B) * (J-B)ᴴ) i j = 0
  rw [Matrix.sub_apply,Matrix.one_apply,ite_eq_right offDiagonal,Matrix.mul_apply]
  have zeroSum : (∑ k : Fin 2, (J-B) i k * ((J-B)ᴴ) k j) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    by_cases h : spectator W.env i = (basis 1).symm k 0
    · have ne : spectator W.env j ≠ (basis 1).symm k 0 := fun same => different (h.trans same.symm)
      simp [Matrix.conjTranspose_apply,vanishes k j ne]
    · simp [vanishes k i h]
  rw [zeroSum,sub_zero]

/-- The zero-qubit adaptive answer uses the original answer query and the
canonical blank certified by the measured source. -/
theorem adaptive_reflection {R : Relation} (A : Program R) (n : ℕ)
    (row : V19NPReachableRows.Row Message) (b : Bool) :
    let W := (adaptivePhysical A.toHardware n 1 (Query.answer n row b)).1
    run (word W) = V19ResponseReflection.matrix (ProverResponseLaw.insert (layout W.env).input) (response W) :=
  reflection_exact _ (V19OpeningSourceResponse.adaptivePhysical_blank _ _ _ _ 0)

end
end OwfCommit.V19OpeningNativeSpare
