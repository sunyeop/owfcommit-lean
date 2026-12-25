import V19OpeningNativeControl
import V19CircuitProofBorrow

/-! Address-level code for the existing controlled-gate implementation, including the borrowed-bit lowering of controlled Toffoli. -/
namespace OwfCommit.V19SelectProofNative

open SimulatorCost V19FiniteGateSet V19SZKPhaseToggle V19FiniteFlagPhase
open V19OpeningControlledGate (controlledToggle)
open V19GateStream (rawStep)
open V19OpeningNativeControl (enableWire dataWire scratchWire)
open V19CircuitProofBorrow (lowered)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19OpeningNativeControl.compileStep
  OwfCommit.V19OpeningNativeControl.gateWord
  OwfCommit.V19OpeningNativeControl.toggleWord
  OwfCommit.V19OpeningNativeControl.compileDistinct from V19OpeningNativeControl

def rotate (i : ℕ) (inv : Bool) : List RawStep :=
  [⟨.t i,true⟩,⟨.t i,true⟩,⟨.h i,inv⟩,⟨.t i,inv⟩,⟨.h i,inv⟩,⟨.t i,false⟩,⟨.t i,false⟩]

def lifted (q : ℕ) (s : RawStep) : List RawStep :=
  match s.gate with
  | .h i => rotate i true ++ [⟨.h i,false⟩,⟨.cnot q i,false⟩,⟨.h i,false⟩] ++ rotate i false
  | .t i => [⟨.toffoli q i (q+1),false⟩,⟨.t (q+1),s.inverse⟩,⟨.toffoli q i (q+1),false⟩]
  | .x i => [⟨.cnot q i,false⟩]
  | .cnot a i => [⟨.toffoli q a i,false⟩]
  | .toffoli a b i =>
    [⟨.toffoli q a (q+1),false⟩,⟨.toffoli (q+1) b i,false⟩,
     ⟨.toffoli q a (q+1),false⟩,⟨.toffoli (q+1) b i,false⟩]

theorem toggle {q : ℕ} (cs : List (Fin q)) (t : Fin q) (nd : (t::cs).Nodup) (arity : cs.length ≤ 2) :
    (OwfCommit.V19OpeningNativeControl.toggleWord cs t nd).map rawStep =
      (V19CircuitProofBorrow.gates t.val (q+1) (q::cs.map Fin.val)).map (fun g => (⟨g,false⟩ : RawStep)) := by
  have h (e : (dataWire t :: scratchWire q :: enableWire q :: cs.map dataWire).Nodup) :=
    V19CircuitProofBorrow.exact_gates (enableWire q :: cs.map dataWire) (dataWire t)
      (scratchWire q) e (by simp; omega)
  unfold OwfCommit.V19OpeningNativeControl.toggleWord controlledToggle reversibleWord
  rw [List.map_map]
  have aux (e : (dataWire t :: scratchWire q :: enableWire q :: cs.map dataWire).Nodup) :
      (borrowed (enableWire q :: cs.map dataWire) (dataWire t) (scratchWire q) e).map lowered =
        V19CircuitProofBorrow.gates t.val (q+1) (q :: cs.map Fin.val) := by
    rw [h,List.map_cons,List.map_map]
    rfl
  rw [← aux (OwfCommit.V19OpeningNativeControl.compileDistinct cs t nd),List.map_map]
  rfl

theorem gate {q : ℕ} (g : Local q) (inv : Bool) :
    (OwfCommit.V19OpeningNativeControl.gateWord g inv).map rawStep = lifted q ⟨g.raw,inv⟩ := by
  cases g with
  | h i => rfl
  | t i => rfl
  | x i => rw [OwfCommit.V19OpeningNativeControl.gateWord,toggle _ _ _ (by simp)]; rfl
  | cnot a i ai => rw [OwfCommit.V19OpeningNativeControl.gateWord,toggle _ _ _ (by simp)]; rfl
  | toffoli a b i ab ai bi => rw [OwfCommit.V19OpeningNativeControl.gateWord,toggle _ _ _ (by simp)]; rfl

theorem step {q : ℕ} (s : Step gates (2^q)) :
    (OwfCommit.V19OpeningNativeControl.compileStep s).map rawStep = lifted q (rawStep s) := by
  obtain ⟨⟨w,e,g⟩,inv⟩ := s
  obtain rfl : w = q := Nat.pow_right_injective Nat.one_lt_two e
  exact gate g inv

theorem word {q : ℕ} (ops : List (Step gates (2^q))) :
    (V19OpeningNativeControl.word ops).map rawStep = (ops.map rawStep).flatMap (lifted q) := by
  induction ops with
  | nil => rfl
  | cons s ops ih =>
    simp only [V19OpeningNativeControl.word,List.map_cons,List.flatMap_cons,List.map_append,step] at *
    rw [ih]

end OwfCommit.V19SelectProofNative
