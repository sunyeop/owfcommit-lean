import OwfCommit.Circuits.RowOperators.Spec
import OwfCommit.Opening.OpeningNativeExchange
import OwfCommit.Circuits.Gates.CanonicalPhaseWords
import OwfCommit.Circuits.Wiring.Basic

/-! The exchange of the two enable sectors is conditional only on the
record register being blank. The scratch qubit is borrowed and restored. -/
namespace OwfCommit.RowOperatorExchange

open Matrix ClassicalInteraction SimulatorCost HeavyParentInstrument
open FiniteGateSet (basis)
open VerifierInputWalk (Steps)
open OpeningNativeControl (bits dataWire enableWire scratchWire encoding encoding_at)
open CanonicalFlagCoordinates (cleanBit spareBit workBit workspaceControls controls_nodup)
open OpeningNativeExchange (selected move)
open CircuitWiring (rename run_rename)
open RowOperatorSpec (frame)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

def record (p w : ℕ) {k : ℕ} (i : Fin k) : Fin (p+k+w) :=
  Fin.castAdd w (Fin.natAdd p i)

def route (p k w : ℕ) : Fin (0+k+2) ↪ Fin (p+k+w+2) where
  toFun i := ⟨if i.val < 2 then p+k+w+i.val else p+(i.val-2),by split <;> omega⟩
  inj' := by
    intro i j e
    have eq := congrArg Fin.val e
    dsimp only at eq
    apply Fin.ext
    split at eq <;> split at eq <;> omega

@[simp] theorem route_target (p k w : ℕ) :
    route p k w (cleanBit 0 k) = enableWire (p+k+w) := rfl

@[simp] theorem route_record (p k w : ℕ) (i : Fin k) :
    route p k w (workBit 0 k i) = dataWire (record p w i) := by
  apply Fin.ext
  change (if 0+2+i.val < 2 then _ else p+(0+2+i.val-2)) = p+i.val
  split <;> omega

def core (k : ℕ) : Steps (0+k+2) :=
  OpeningNativeExchange.word (workspaceControls 0 k) (fun _ => false)
    (cleanBit 0 k) (spareBit 0 k) (controls_nodup 0 k)

def exchange (p k w : ℕ) : Steps (p+k+w+2) := rename (route p k w) (core k)

def empty (p k w : ℕ) (x : Bits (p+k+w)) : Bool :=
  decide (∀ i : Fin k, x (record p w i) = false)

variable {p k w d n : ℕ}

theorem frame_empty (dim : d = 2^p) (a : Fin d) (s : Bits k) (h : Bits w) :
    empty p k w (frame dim a s h) = true ↔ s = fun _ => false := by
  simp [empty,record,frame,funext_iff]

theorem hit (x : Bits (p+k+w)) (b : Bool) :
    selected (workspaceControls 0 k) (fun _ => false) (bits b x ∘ route p k w) =
      empty p k w x := by
  apply Bool.eq_iff_iff.mpr
  simp [selected,workspaceControls,List.all_map,List.all_eq_true,empty]

theorem enable (x : Bits n) (b c : Bool) :
    Function.update (bits b x) (enableWire n) c = bits c x := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i : Fin 2 => ?_) j
  · rw [Function.update_of_ne (show dataWire i ≠ enableWire n by
      intro h
      have e := congrArg Fin.val h
      change i.val = n+0 at e
      omega)]
    simp [bits]
  · fin_cases i <;> simp [bits,enableWire,Function.update]

theorem move_local (x : Bits (p+k+w)) (b : Bool) :
    move (workspaceControls 0 k) (fun _ => false) (cleanBit 0 k) (bits b x ∘ route p k w) =
      bits (xor b (empty p k w x)) x ∘ route p k w := by
  rw [move,hit,← enable x b (xor b (empty p k w x))]
  funext i
  by_cases same : i = cleanBit 0 k
  · subst i
    simp
  · have ne : route p k w i ≠ enableWire (p+k+w) :=
      (route p k w).injective.ne same
    simp only [Function.comp_apply,Function.update_of_ne same,Function.update_of_ne ne]

theorem entry (x : Bits (p+k+w)) (b : Bool) (i : Fin (2^(p+k+w+2))) :
    run (exchange p k w) i (encoding b (basis _ x)) =
      if i = encoding (xor b (empty p k w x)) (basis _ x) then 1 else 0 := by
  obtain ⟨y,rfl⟩ := (basis (p+k+w+2)).surjective i
  rw [encoding_at,encoding_at,exchange,run_rename]
  let c := xor b (empty p k w x)
  have ne (i : Fin (p+k+w+2)) (h : i ∉ Set.range (route p k w)) :
      bits c x i = bits b x i := by
    have m : i ≠ enableWire (p+k+w) := fun e => h ⟨cleanBit 0 k,e.symm⟩
    rw [← enable x b c,Function.update_of_ne m]
  split
  · rename_i out
    rw [core,OpeningNativeExchange.entry,move_local]
    apply if_congr _ rfl rfl
    rw [(basis _).injective.eq_iff]
    constructor
    · intro eq
      funext i
      by_cases t : i ∈ Set.range (route p k w)
      · obtain ⟨j,rfl⟩ := t
        exact congrFun eq j
      · exact (out i t).trans (ne i t).symm
    · intro eq
      rw [eq]
  · rename_i out
    rw [ite_eq_right]
    exact fun eq => out (fun j hj => (congrFun ((basis _).injective eq) j).trans (ne j hj))

end
end OwfCommit.RowOperatorExchange
