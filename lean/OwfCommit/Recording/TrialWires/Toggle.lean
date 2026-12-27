import OwfCommit.Circuits.AdaptiveControl.AdaptiveControlledWord
import OwfCommit.Binding.FiniteFlagPhase

/-! The live flag is toggled exactly on a given all-zero workspace.
The data and the borrowed wire are restored, including on uninitialized inputs. -/
namespace OwfCommit.TrialWireToggle
open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open OpeningNativeControl SZKPhaseToggle FiniteFlagPhase
open scoped Classical

open private OwfCommit.OpeningNativeControl.data_ne_enable
  OwfCommit.OpeningNativeControl.data_ne_scratch
  OwfCommit.OpeningNativeControl.enable_ne_scratch
  OwfCommit.OpeningNativeControl.data_eq from OwfCommit.Opening.OpeningNativeControl
open private OwfCommit.SZKPhaseReflection.not_all_aux from OwfCommit.Simulation.Implementation.PhaseReflection
open private OwfCommit.FiniteFlagPhase.execPerm
  OwfCommit.FiniteFlagPhase.execPerm_apply from OwfCommit.Binding.FiniteFlagPhase

noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {q : ℕ} (ws : List (Fin q)) (h : ws.Nodup)

abbrev controls := ws.map dataWire

theorem separate (h : ws.Nodup) :
    (enableWire q :: scratchWire q :: controls ws).Nodup := by
  have hmap : (controls ws).Nodup :=
    h.map (fun a b he => (OwfCommit.OpeningNativeControl.data_eq a b).mp he)
  have hs : scratchWire q ∉ controls ws := by
    simp [controls,List.mem_map,OwfCommit.OpeningNativeControl.data_ne_scratch]
  have he : enableWire q ∉ controls ws := by
    simp [controls,List.mem_map,OwfCommit.OpeningNativeControl.data_ne_enable]
  exact .cons (by simp [he,OwfCommit.OpeningNativeControl.enable_ne_scratch q]) (.cons hs hmap)

def toggles (h : ws.Nodup) :=
  (controls ws).map xToggle ++
    borrowed (controls ws) (enableWire q) (scratchWire q) (separate ws h) ++
    (controls ws).map xToggle

def word (h : ws.Nodup) : WireWord (q+2) := reversibleWord (toggles ws h)

theorem length (h : ws.Nodup) :
    (word ws h).length ≤ 2 * ws.length + (ws.length + 1)^3 := by
  have lim := borrowed_length_le (controls ws) (enableWire q) (scratchWire q) (separate ws h)
  simp only [word,reversibleWord_length,toggles,List.length_append,List.length_map,
    controls] at lim ⊢
  omega

def clean (x : Bits q) := ws.all fun i => !(x i)

theorem action (h : ws.Nodup) (x : Bits q) (b : Bool) :
    execute (toggles ws h) (bits b x) = bits (xor b (clean ws x)) x := by
  let y := execute ((controls ws).map xToggle) (bits b x)
  have nodup := (separate ws h).of_cons.of_cons
  have ne : enableWire q ∉ controls ws :=
    fun hin => (List.nodup_cons.mp (separate ws h)).1 (List.mem_cons_of_mem _ hin)
  have neg (z : Bits (q+2)) (i : Fin (q+2)) :
      execute ((controls ws).map xToggle) z i = if i ∈ controls ws then !(z i) else z i :=
    OwfCommit.SZKPhaseReflection.not_all_aux xToggle
      (fun _ _ => by simp [xToggle,Toggle.apply,SZKPhaseToggle.update]) _ nodup z i
  have all : (controls ws).all y = clean ws x := by
    rw [controls,List.all_map,clean]
    rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    have mem : dataWire i ∈ controls ws := List.mem_map_of_mem hi
    simp only [Function.comp_apply,y,neg,ite_eq_left mem,bits_data]
  have en : y (enableWire q) = b := by simp only [y,neg,ite_eq_right ne,bits_enable]
  have rest (i : Fin (q+2)) (hi : i ≠ enableWire q) :
      execute (toggles ws h) (bits b x) i = bits b x i := by
    rw [toggles,execute_append,execute_append,borrowed_correct,neg,update_other _ _ _ hi]
    rw [neg]
    split <;> simp
  funext i
  refine Fin.addCases (fun j => ?_) (fun j : Fin 2 => ?_) i
  · rw [rest _ (OwfCommit.OpeningNativeControl.data_ne_enable j)]
    simp
  · fin_cases j
    · change execute _ _ (enableWire q) = bits _ _ (enableWire q)
      rw [toggles,execute_append,execute_append,borrowed_correct,neg,ite_eq_right ne,update_at,bits_enable]
      exact congrArg₂ xor en all
    · change execute _ _ (scratchWire q) = bits _ _ (scratchWire q)
      rw [rest _ (OwfCommit.OpeningNativeControl.enable_ne_scratch q).symm]
      simp

theorem entry (h : ws.Nodup) (x : Bits q) (b : Bool) (i : Fin (2^(q+2))) :
    run (word ws h) i (encoding b (basis q x)) =
      if i = encoding (xor b (clean ws x)) (basis q x) then 1 else 0 := by
  rw [word,reversibleWord_exact]
  simp only [SZKPhaseColumns.column, encoding_at,Equiv.permCongr_apply,
    Equiv.symm_apply_apply,OwfCommit.FiniteFlagPhase.execPerm_apply,action]

end
end OwfCommit.TrialWireToggle
