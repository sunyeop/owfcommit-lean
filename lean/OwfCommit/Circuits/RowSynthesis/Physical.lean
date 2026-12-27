import OwfCommit.Circuits.RowSynthesis.Family
import OwfCommit.Circuits.RowSynthesis.Base

/-! Exact physical words for the finite-precision row programs.
Both use only the true sender memory between calls. The local action
pays no approximation error beyond the earlier finite node bound. -/
namespace OwfCommit.RowSynthesisPhysical

open Matrix SimulatorCost ClassicalInteraction VerifierInputWalk HeavyParentInstrument
open RowSynthesisFrames RowSynthesisCoin RowSynthesisPlaces RowSynthesisBudget
open RowSynthesisCalls RowSynthesisPulse RowSynthesisReform RowSynthesisPost
open RowSynthesisObserved RowSynthesisBase MeasuredProgramPlan
open RowSynthesisRepeat (zero)
open RowSynthesisRead (success switched expose)
open CHVFullSpaceNode (Workspace finishRow liveControl)
open RowSynthesisProjection (Label)
open RowOperatorSpec (Setup)
open MeasuredProgramLocal (block action)
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2500

variable {w d p j : ℕ} {Q : Type} {P : Bits w → Program (Option (Bool × Q)) d}
  (S : Setup P p j) (c : Coin) (r pad : ℕ)

local notation "Y" => Bits (w+1)
local notation "N" => probes c r
local notation "K" => RowSynthesisBudget.width c r
local notation "T" => total w c.bits N K
local notation "V" => env j T pad
local notation "A" => RowSynthesisAnswer.program S c N K pad
local notation "B" => RowSynthesisHolding.program S c N K pad
local notation "L" => Label w c

def normal (y : Y) := physical S.dim.symm (shape p j T pad) (A (some y)).word

def switch := physical S.dim.symm (shape p j T pad) ((B).word ++ (A none).word)

variable (room : Enough S c (probes c r) (RowSynthesisBudget.width c r) pad)

include room in
theorem normal_entry (y : Y) (t : Tag P c) :
    block (normal S c r pad y) (normalTag S c N K pad t) = success P c r y t := by
  rcases t with ⟨l,s⟩
  refine (entry P S.dim.symm (shape p j T pad) (A (some y)).word _
    (mark S pad (ready c N K (zero _) (zero N) false l)) (blank S c N K pad) s).trans ?_
  rw [← link,← link]
  exact congrArg (expose P s)
    ((RowSynthesisAnswerLaw.proof S c pad r room (some y) (zero _)).slice l)

include room in
theorem switch_entry (hr : 0 < r) (t : Y × Tag P c) :
    block (switch S c r pad) (switchTag S c N K pad t) = switched P c r t := by
  rcases t with ⟨y,l,s⟩
  refine (entry P S.dim.symm (shape p j T pad) ((B).word ++ (A none).word) _
    (mark S pad (ready c N K y (zero N) false l)) (blank S c N K pad) s).trans ?_
  rw [← link,← link]
  have a := RowSynthesisHolding.proof S c pad r room
  have b := RowSynthesisAnswerLaw.proof S c pad r room none y
  have e := RowSynthesisProgram.combine (P := P) (c := c) (r := r) (y := y) a b
    (separate S c N K pad room y) hr l
  exact congrArg (expose P s) e

variable (decode : Bits w → Bits j → Option Q)
  (exact_read : ∀ h s, decode h (S.code s) = liveControl P h s)

include room in
theorem normal_support (y : Y) (x : Bits V)
    (on : regular S c N K pad decode x ≠ none) (nz : block (normal S c r pad y) x ≠ 0) :
    x ∈ Set.range (normalTag S c N K pad) := by
  obtain ⟨u,s,rfl⟩ := valid_of_reach S c N K pad (A (some y)).word
    (kept S c N K pad room (some y)) x nz
  exact regular_support S c N K pad decode u s on

include room in
theorem switch_support (x : Bits V)
    (on : switching S c N K pad decode x ≠ none) (nz : block (switch S c r pad) x ≠ 0) :
    x ∈ Set.range (switchTag S c N K pad) := by
  obtain ⟨u,s,rfl⟩ := valid_of_reach S c N K pad ((B).word ++ (A none).word)
    (joined S c N K pad room) x nz
  exact switching_support S c N K pad decode u s on

include room exact_read in
theorem run_normal (y : Y) (b : ℕ) (small : V ≤ b)
    (E : Option (Bits w × Bool × Q) → Operator d) (abort : E none = 0) :
    eval (action b (normal S c r pad y) (regular S c N K pad decode)) 1 [] E =
    EffectBound.pull (finishRow P (RowSynthesisNode.rewind P c r y)) E := by
  refine MeasuredProgramLocal.realize b (normal S c r pad y) (normalTag S c N K pad)
    (regular S c N K pad decode) (success P c r y) (normal_entry S c r pad room y)
    (normal_support S c r pad room decode y) small
    (finishRow P (RowSynthesisNode.rewind P c r y)) ?_ E abort
  intro F hf
  rw [RowSynthesisRead.normal P c r y F hf]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun x => (success P c r y i)ᴴ * F x * success P c r y i)
    (regular_eq S c N K pad decode exact_read i).symm

include room exact_read in
theorem run_switch (hr : 0 < r) (b : ℕ) (small : V ≤ b)
    (E : Option (Bits w × Bool × Q × Y) → Operator d) (abort : E none = 0) :
    eval (action b (switch S c r pad) (switching S c N K pad decode)) 1 [] E =
    EffectBound.pull (finishRow P (RowSynthesisNode.switch P c r hr)) E := by
  refine MeasuredProgramLocal.realize b (switch S c r pad) (switchTag S c N K pad)
    (switching S c N K pad decode) (switched P c r) (switch_entry S c r pad room hr)
    (switch_support S c r pad room decode) small (finishRow P (RowSynthesisNode.switch P c r hr))
    ?_ E abort
  intro F hf
  rw [RowSynthesisRead.switching P c r hr F hf]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun x => (switched P c r i)ᴴ * F x * switched P c r i)
    (switching_eq S c N K pad decode exact_read i).symm

end
end OwfCommit.RowSynthesisPhysical
