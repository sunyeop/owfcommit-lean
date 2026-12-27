import OwfCommit.Circuits.RowSynthesis.Register
import OwfCommit.Circuits.RowSynthesis.Program

/-! Physical execution of both row operations, including the exact
switching path. The readout may reject extra basis states uniformly. -/
namespace OwfCommit.RowSynthesisLocal

open Matrix SimulatorCost ClassicalInteraction HeavyParentInstrument
open RowSynthesisWord RowSynthesisRead RowSynthesisRegister RowSynthesisProgram
open RowSynthesisCoin RowSynthesisProjection RowSynthesisObserved RowSynthesisBudget
open CHVFullSpaceNode CoherentSimulationPad MeasuredProgramPlan
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

variable {w d p e : ℕ} {Q : Type} (P : Bits w → Program (Option (Bool × Q)) d)
   (c : Coin) (r : ℕ) (size : 2^p = d)
local notation "L" => Label w c
local notation "Y" => Bits (w+1)
local notation "N" => probes c r

theorem normal (y : Y) (B : Body (p+e) N)
    (start : Workspace P → Bits e) (blank : start none = zeros e)
    (address : Tag P c ↪ Bits e)
    (R : Responds (p := p+e) P c r B y (register P size start)
      (fun l => register P size (fun s => address (l,s)))) (t : Tag P c) :
    MeasuredProgramLocal.block (typed size e B.word) (address t) = success P c r y t := by
  rcases t with ⟨l,s⟩
  apply (RowSynthesisRegister.entry P size (fun z => address (l,z)) start blank _ s).trans
  exact congrArg (expose P s) (R.slice l)

theorem switching (B T : Body (p+e) N) (hr : 0 < r)
    (start : Workspace P → Bits e) (blank : start none = zeros e)
    (address : Y × Tag P c ↪ Bits e) (kept : Y → Workspace P → Bits e)
    (A : Captures (p := p+e) P c r B (register P size start)
      (fun y => register P size (kept y)))
    (R : ∀ y, Responds (p := p+e) P c r T y (register P size (kept y))
      (fun l => register P size (fun s => address (y,l,s))))
    (J : ∀ y, Separate (P := P) (c := c) (p := p+e) B.word T.word
      (register P size start) (register P size (kept y))
      (fun l => register P size (fun s => address (y,l,s)))) (t : Y × Tag P c) :
    MeasuredProgramLocal.block (typed size e (B.word ++ T.word)) (address t) = switched P c r t := by
  rcases t with ⟨y,l,s⟩
  apply (RowSynthesisRegister.entry P size (fun z => address (y,l,z)) start blank _ s).trans
  exact congrArg (expose P s) (combine A (R y) (J y) hr l)

theorem run_normal (y : Y) (B : Body (p+e) N)
    (address : Tag P c ↪ Bits e) (post : Bits e → Option (Bits w × Bool × Q))
    (decode : ∀ i, post (address i) = reply P c i)
    (support : ∀ x, post x ≠ none → MeasuredProgramLocal.block (typed size e B.word) x ≠ 0 →
      x ∈ Set.range address)
    (steps : ∀ t, MeasuredProgramLocal.block (typed size e B.word) (address t) = success P c r y t)
    (k : ℕ) (small : e ≤ k) (E : Option (Bits w × Bool × Q) → Operator d) (none : E none = 0) :
    eval (MeasuredProgramLocal.action k (typed size e B.word) post) 1 [] E =
      EffectBound.pull (finishRow P (RowSynthesisNode.rewind P c r y)) E := by
  refine MeasuredProgramLocal.realize k (typed size e B.word) address post (success P c r y)
    steps support small (finishRow P (RowSynthesisNode.rewind P c r y)) ?_ E none
  intro F abort
  rw [RowSynthesisRead.normal P c r y F abort]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun x => (success P c r y i)ᴴ * F x * success P c r y i) (decode i).symm

theorem run_switch (B T : Body (p+e) N) (hr : 0 < r)
    (address : Y × Tag P c ↪ Bits e) (post : Bits e → Option (Bits w × Bool × Q × Y))
    (decode : ∀ i, post (address i) = report P c i)
    (support : ∀ x, post x ≠ none →
      MeasuredProgramLocal.block (typed size e (B.word ++ T.word)) x ≠ 0 → x ∈ Set.range address)
    (steps : ∀ t, MeasuredProgramLocal.block (typed size e (B.word ++ T.word)) (address t) =
      switched P c r t)
    (k : ℕ) (small : e ≤ k) (E : Option (Bits w × Bool × Q × Y) → Operator d)
    (empty : E none = 0) :
    eval (MeasuredProgramLocal.action k (typed size e (B.word ++ T.word)) post) 1 [] E =
      EffectBound.pull (finishRow P (RowSynthesisNode.switch P c r hr)) E := by
  refine MeasuredProgramLocal.realize k (typed size e (B.word ++ T.word)) address post
    (switched P c r) steps support small (finishRow P (RowSynthesisNode.switch P c r hr)) ?_ E empty
  intro F abort
  rw [RowSynthesisRead.switching P c r hr F abort]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun x => (switched P c r i)ᴴ * F x * switched P c r i) (decode i).symm

end
end OwfCommit.RowSynthesisLocal
