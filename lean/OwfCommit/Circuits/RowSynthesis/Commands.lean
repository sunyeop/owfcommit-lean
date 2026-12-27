import OwfCommit.Circuits.RowSynthesis.Words
import OwfCommit.Circuits.RowSynthesis.Answer
import OwfCommit.Circuits.RowSynthesis.Holding
import OwfCommit.Circuits.RowSynthesis.Reform

/-! Uniform emission of both words at general row parameters. All
independent calls share one scratch suffix. -/
namespace OwfCommit.RowSynthesisCommands

open SimulatorCost VerifierInputWalk
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmLoop
open GateArithmeticTable (room lift index source extended)
open RowSynthesisLayout RowSynthesisLenses RowSynthesisCalls
open RowSynthesisFeed RowSynthesisWords
open VerifierInputList (Commands)
open VerifierInputLoad (raw cast_raw)
open GateStream (rawStep)
open RowSynthesisReform (physical)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] RowSynthesisCalls.capacity

namespace Design

variable (z : RowSynthesisLayout.Design)

def answer (o : Option z.Y) := RowSynthesisAnswer.program z.setup z.c z.n z.k z.pad o
def record := RowSynthesisHolding.program z.setup z.c z.n z.k z.pad
theorem room : Enough z.setup z.c z.n z.k z.pad := enough z.setup z.c z.n z.k

end Design

variable {X : Type} {r d n : X → ℕ} {u : X → Word} {z : X → RowSynthesisLayout.Design}
    (S : Sizes r u z) (A : Sender r u z)
    {o : ∀ x, Option (z x).Y} (G : Goal r u z o)
    {i : ∀ x, Fin (z x).n} (I : Num r u (fun x => (i x).val))

include S A G I in
theorem answer_step :
    Built r u (fun x => (Design.answer (z x) (o x)).filter.test (i x)) := by
  have L := vote_code S (i := i) I
  have g := phase S (projection S L G) (fun x => (Design.room (z x)).projection _ _)
  have c := phase S (clear_label S L) (fun x => (Design.room (z x)).label _)
  have b := phase S (clear_choice S L) (fun x => (Design.room (z x)).choice _)
  have h := single S S.votesPos (i := i) I
  have row := sender S A S.rowPos
  have l := Built.sandwich S.input (Built.reverse S.input (mix S S.activePos)) c
  have v := Built.append S.input g (Built.sandwich S.input (Built.reverse S.input row) l)
  have p := Built.sandwich S.input (Built.reverse S.input (mix S S.selectorPos)) b
  exact Built.step S.input h v p

include S A I in
theorem record_step :
    Built r u (fun x => (Design.record (z x)).filter.test (i x)) := by
  have L := record_code S (i := i) I
  have g := phase S (twist S L) (fun x => (Design.room (z x)).twist _)
  have b := phase S (clear_row S L) (fun x => (Design.room (z x)).probe _)
  have h := single S S.historyPos (i := i) I
  have l := Built.sandwich S.input (sender S A S.probePos) g
  have v := Built.sandwich S.input (Built.reverse S.input (mix S S.probePos)) b
  exact Built.step S.input h l v

include S A in
theorem record_seed : Built r u (fun x => (Design.record (z x)).seed) := by
  let a := fun x => RowSynthesisHolding.pivot (z x).p (z x).j (z x).w (z x).c
    (z x).n (z x).k (z x).pad
  have head := Built.toggle (i := fun x => a x 0) S.input
    (plus S.input S.front (S.targetPos.point S.input (i := fun _ => 0) (number S.input 0)))
  have tail := mix S S.fourierPos
  have g := phase S (first S) (fun x => (Design.room (z x)).initial)
  have v := Built.sandwich S.input (sender S A S.fourierPos) g
  exact Built.append S.input (Built.append S.input (Built.append S.input head tail) v)
    (mix S S.targetPos)

include S A G in
theorem answer :
    Built r u (fun x => (Design.answer (z x) (o x)).word) := by
  have seed := Built.append S.input (mix S S.activePos) (sender S A S.rowPos)
  have h := S.probes
  have g := phase S (vote S) (fun x => (Design.room (z x)).ballot)
  have t := answer_step (S.under h) (A.under S.input h) (G.under S.input h)
    (i := fun x => x.2) (index S.input h)
  have filter := Built.filter (C := fun x => (Design.answer (z x) (o x)).filter)
    S.input h (mix S S.selectorPos) t (Built.nil S.input) g
  exact Built.append S.input seed filter

include S A in
theorem record :
    Built r u (fun x => (Design.record (z x)).word) := by
  have h := S.probes
  have g := phase S (RowSynthesisFeed.compare S) (fun x => (Design.room (z x)).grid)
  have t := record_step (S.under h) (A.under S.input h) (i := fun x => x.2) (index S.input h)
  have filter := Built.filter (C := fun x => (Design.record (z x)).filter)
    S.input h (mix S S.probePos) t (mix S S.finalGridPos) g
  exact Built.append S.input (record_seed S A) filter

include S A in
theorem joined :
    Built r u (fun x => (Design.record (z x)).word ++ (Design.answer (z x) none).word) :=
  Built.append S.input (record S A) (answer S A (remembered S))

theorem raw_physical {p e q d : ℕ} (size : 2^p = d) (width : q = p+e) (l : Steps q) :
    (physical size width l).gates.map raw = l.map rawStep := by
  subst q
  exact cast_raw (RowSynthesisWord.width size e) l

theorem physical_commands {p e q : X → ℕ} {l : ∀ x, Steps (q x)}
    (size : ∀ x, 2^p x = d x) (width : ∀ x, q x = p x + e x)
    (B : Built r u l) :
    Commands r u (fun x => (physical (size x) (width x) (l x)).gates.map raw) := by
  simp only [raw_physical]
  exact B

end
end OwfCommit.RowSynthesisCommands
