import OwfCommit.Opening.TerminalCircuit.Shift
import OwfCommit.Opening.TerminalCircuit.Pad

/-! Use one common private width for the measured calls, the terminal
preparation and the terminal readout. The last two stages have no
environment and preserve the measured prefix unchanged. -/
namespace OwfCommit.TerminalCircuitPlan

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open VerifierInputWalk (Steps)
open ProverInitializationScript (History)
open TerminalCircuitLocal (Test)
open TerminalCircuitArm (Coord desc desc_inj desc_length)
open TerminalCircuitPack (blank blank_position)
open TerminalCircuitView (View)
open RoundSchedulePlan (Plan pad pad_read bytes)
open CoherentSimulationShape (Setup physical)
open CoherentSimulationLayout (stage)
open CoherentSimulationStage (ComputesPlan Bounded state)
open ArgumentImplementationPad (matrix position widen Correct)
open ArgumentImplementationPrepare (direct)
open UniformWordMachine (Machine)
open MeasuredGateError (kraus)
open ProverResponseLaw (insert)
open SimulationBranchTree (traces length_outcome outcome_injective)
open CHVBranchTransport (embed)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2400

abbrev Short (e t : ℕ) := {h : History e // h.length ≤ t}

structure Job (p e t : ℕ) where
  calls : Plan (2^p) e
  test : Bits 2 → Short e t → Test p

variable {p e t k a : ℕ}

def compress (e : ℕ) (h : History k) := h.map (pad e)

def short (e t : ℕ) (h : History k) : Short e t :=
  ⟨compress e (h.take t),by simp [compress]⟩

def expand (k : ℕ) (h : History e) := h.map (pad k)

@[simp] theorem length_expand (k : ℕ) (h : History e) : (expand k h).length = h.length :=
  List.length_map _

theorem compress_expand (fit : e ≤ k) (h : History e) : compress e (expand k h) = h := by
  simp only [compress,expand,List.map_map,Function.comp_def,pad_read fit]
  exact List.map_id h

theorem pad_mono {b : ℕ} (h : b ≤ e) (_le : e ≤ k) (v : Bits b) :
    pad k (pad e v) = pad k v := by
  funext i
  simp only [pad]
  by_cases l : i.val < e
  · simp only [dite_eq_left l]
  · rw [dite_eq_right l,dite_eq_right (by omega : ¬ i.val < b)]

theorem expand_none (k : ℕ) (h : History e) :
    expand k (h ++ [fun _ => false]) = expand k h ++ [fun _ => false] := by
  have eq : pad k (fun _ : Fin e => false) = fun _ => false := by
    funext i
    simp [pad]
  simp only [expand,List.map_append,List.map_cons,List.map_nil,eq]

theorem expand_some (h : History e) {b : ℕ} (h₁ : b ≤ e) (h₂ : e ≤ k) (v : Bits b) :
    expand k (h ++ [pad e v]) = expand k h ++ [pad k v] := by
  simp only [expand,List.map_append,List.map_cons,List.map_nil,pad_mono h₁ h₂]

variable (A : Job p e t)

structure Covers (A : Job p e t) (a k : ℕ) : Prop where
  size : e ≤ k
  valid : ∀ h W, A.calls.word h = some W → Correct W ∧ W.env ≤ e ∧ W.gates.length ≤ e
  space : ∀ x h, (A.test x h).q ≤ p+a
  instructions : ∀ x h, (A.test x h).prepare.length ≤ k ∧ (A.test x h).read.length ≤ k

variable (C : Covers A a k)

def arm (x : Bits 2) (h : Short e t) : Test p :=
  TerminalCircuitPad.pad (A.test x h) (C.space x h)

def prep (x : Bits 2) (h : Short e t) : Steps (p+a) := (arm A C x h).prepare
def read (x : Bits 2) (h : Short e t) : Steps (p+a) := (arm A C x h).read

def plan (x : Bits 2) : Plan (2^(p+a)) k where
  word h := if h.length < t then (A.calls.word (compress e h)).map (fun W => widen W a)
    else if h.length = t then some (direct (prep A C x (short e t h))).word
    else some (direct (read A C x (short e t h))).word
  accept _ := false

abbrev setup (p a k t : ℕ) (header : List Bool) : Setup := ⟨p+a,k,t+2,2,header⟩

theorem ready {q : ℕ} (w : Steps q) (le : w.length ≤ k) :
    Correct (direct w).word ∧ (direct w).word.env ≤ k ∧ (direct w).word.gates.length ≤ k :=
  ⟨fun _ => rfl,Nat.zero_le _,(ProverInitializationWord.gate_count q 0 w).trans_le le⟩

theorem prep_size (x : Bits 2) (h : Short e t) :
    (prep A C x h).length ≤ k ∧ (read A C x h).length ≤ k := by
  simpa only [prep,read,arm,TerminalCircuitPad.pad,TerminalCircuitPack.lift,CircuitWiring.rename,
    List.length_map] using C.instructions x h

theorem bounded (header : List Bool) : Bounded (setup p a k t header) (plan A C) := by
  constructor
  intro x h _ W V
  change History k at h
  dsimp only [plan] at V
  split at V
  · obtain ⟨U,eq,rfl⟩ := Option.map_eq_some_iff.mp V
    obtain ⟨_,E,S⟩ := C.valid _ _ eq
    exact ⟨fun _ => rfl,E.trans C.size,(TerminalCircuitShift.count p a U).trans_le (S.trans C.size)⟩
  · split at V
    · obtain rfl := Option.some.inj V
      exact ready _ (prep_size A C x (short e t h)).1
    · obtain rfl := Option.some.inj V
      exact ready _ (prep_size A C x (short e t h)).2

theorem before (x : Bits 2) (h : History e) (lt : h.length < t) :
    (plan A C x).word (expand k h) = (A.calls.word h).map (fun W => widen W a) := by
  simp only [plan,length_expand,ite_eq_left lt,compress_expand C.size]

include C in
theorem recover (h : History e) (l : h.length = t) (w : History k) :
    short e t (expand k h ++ w) = ⟨h,l.le⟩ := by
  apply Subtype.ext
  change compress e _ = _
  rw [List.take_left' ((length_expand k h).trans l),compress_expand C.size]

theorem last (x : Bits 2) (h : History e) (l : h.length = t) :
    (plan A C x).word (expand k h) =
      some (direct (prep A C x ⟨h,l.le⟩)).word := by
  have r := recover A C h l []
  rw [List.append_nil] at r
  simp only [plan,length_expand,l,lt_self_iff_false,ite_false,ite_true,r]

theorem final (x : Bits 2) (h : History e) (l : h.length = t) :
    (plan A C x).word (expand k h ++ [fun _ => false]) =
      some (direct (read A C x ⟨h,l.le⟩)).word := by
  have r := recover A C h l [fun _ => false]
  simp only [plan,List.length_append,length_expand,l,List.length_singleton,
    ite_eq_right (by omega : ¬ t + 1 < t),ite_eq_right (by omega : ¬ t + 1 = t),r]

end
end OwfCommit.TerminalCircuitPlan
