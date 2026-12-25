import V19EmitProofUniform
import V19EmitProofLayout

/-! Uniform generation of the addressed phase packets. No packet
depends on the contents of the sender register. Data-dependent
fields are represented by their wire addresses. -/
namespace OwfCommit.V19EmitProofFeed

open V19StackProofCode (Word)
open V19StackProofUnary (ones)
open V19RoutineProofCalc V19RoutineProofJoin V19RoutineProofLoop
open V19CircuitProofTable (room lift index source extended)
open V19RoutineProofTable (Given)
open V19RoutineProofSum (numEq)
open V19EmitProofFrames V19EmitProofLayout V19EmitProofLenses V19EmitProofCalls
open V19EmitProofUniform V19EmitProofRequest
open V19ProbeProofLoad (Address code)
open V19ProbeProofUniform (SignMachine)
open V19DecodeProofList (Commands)
open V19GateStream (rawStep)
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r d n pad : X → ℕ} {u : X → Word}

structure Feed (r : X → ℕ) (u : X → Word) (R : ∀ x, Request (d x)) : Prop where
  fixed : ∃ M, ∀ x, (R x).signer = M
  input : Table r u (fun x => (R x).input)

namespace Feed
variable {R : ∀ x, Request (d x)} (F : Feed r u R)
include F

theorem cost (input : Fits r u) :
    Num r u (fun x => (R x).space) := by
  obtain ⟨M,h⟩ := F.fixed
  apply numEq (space input M F.input)
  intro x
  simp only [Request.space,h]

theorem word (input : Fits r u) (D : Num r u d) (P : Num r u pad)
    (enough : ∀ x, (R x).space ≤ pad x) :
    Commands r u (fun x => ((R x).word (pad x)).map rawStep) := by
  obtain ⟨M,h⟩ := F.fixed
  have eq (x : X) : Request.mk M (R x).input = R x := by rw [← h x]
  apply (emit input M D F.input P (fun x => by rw [eq x]; exact enough x)).output
  intro x
  dsimp only
  rw [eq x]

end Feed

variable {z : X → Design} {o : ∀ x, Option (z x).Y} {l : ∀ x, Address (z x).δ}

def Goal (r : X → ℕ) (u : X → Word) (z : X → Design) (o : ∀ x, Option (z x).Y) :=
  Table r u (fun x => goal (z x).p (z x).j (z x).w (z x).c (z x).n (z x).k (o x))

theorem Goal.under (G : Goal r u z o) (input : Fits r u) (N : Num r u n) :
    Goal (source n r) (extended n u) (fun i => z i.1) (fun i => o i.1) :=
  V19EmitProofLayout.under input N G

variable (S : Sizes r u z)
include S

theorem offset {f : ∀ x, Fin (n x) ↪ Fin (z x).t} (F : Offset r u f) :
    Given r u n (fun x i => ones (V19EmitProofField.wire (z x).p (z x).j (f x i)).val) := by
  have N := F.width
  exact plus (room S.input N) (lift S.input N S.front)
    (b := fun i : Range n => (f i.1 i.2).val) (F.table S.input)

theorem read {f : ∀ x, Fin (n x) ↪ Fin (z x).t} (F : Offset r u f) :
    Table r u (fun x => span (z x).p (z x).j (f x)) :=
  V19EmitProofUniform.field (f := fun x => V19EmitProofField.wire (z x).p (z x).j ∘ f x)
    S.input F.width (offset S F)

theorem at_code {f : ∀ x, Fin (n x) ↪ Fin (z x).t} (F : Offset r u f)
    {i : ∀ x, Fin (n x)} (I : Num r u (fun x => (i x).val)) :
    Num r u (fun x => code (atWire (z x).p (z x).j (f x (i x)))) :=
  plus S.input (plus S.input S.front (F.point S.input (i := i) I)) (number S.input 2)

theorem output_code : Num r u (fun x => code (output (t := (z x).t) (z x).setup)) :=
  plus S.input (plus S.input S.mem S.reply) (number S.input 2)

theorem choice_code : Num r u (fun x => code (atWire (z x).p (z x).j
    (selector (z x).w (z x).b (z x).n (z x).k 0))) :=
  at_code S S.selectorPos (i := fun _ => 0) (number S.input 0)

theorem grid_code : Num r u (fun x => code (atWire (z x).p (z x).j
    (finalGrid (z x).w (z x).b (z x).n (z x).k (Fin.natAdd (z x).k (0:Fin 1))))) :=
  at_code S S.finalGridPos (i := fun x => Fin.natAdd (z x).k (0:Fin 1))
    (plus S.input S.width (number S.input 0))

theorem vote_code {i : ∀ x, Fin (z x).n} (I : Num r u (fun x => (i x).val)) :
    Num r u (fun x => code (enableVote (z x).p (z x).j (z x).w (z x).c (z x).n (z x).k (i x))) :=
  at_code S S.votesPos (i := i) I

theorem record_code {i : ∀ x, Fin (z x).n} (I : Num r u (fun x => (i x).val)) :
    Num r u (fun x => code (enableRecord (z x).p (z x).j (z x).w (z x).c (z x).n (z x).k (i x))) :=
  at_code S S.historyPos (i := i) I

theorem remembered : Goal r u z (fun _ => none) := read S S.targetPos

theorem provided {y : ∀ x, (z x).Y} (H : Computes r u (fun x => List.ofFn (y x))) :
    Goal r u z (fun x => some (y x)) := literals S.input H

theorem vote : Feed r u (fun x => ballot (z x).p (z x).j (z x).w (z x).c (z x).n (z x).k) :=
  ⟨⟨V19ProbeProofEndpoint.suite.voteMachine.plain,fun _ => rfl⟩,read S S.votesPos⟩

theorem compare : Feed r u (fun x =>
    compareGrid (z x).p (z x).j (z x).w (z x).c (z x).n (z x).k) :=
  ⟨⟨V19ProbeProofEndpoint.suite.gridMachine.plain,fun _ => rfl⟩,
   pack S.input S.total (pack S.input S.flips (pack S.input S.grid
     (join S.input (read S S.historyPos)
       (join S.input (read S S.gridPos) (one S.input (grid_code S))))))⟩

theorem first : Feed r u (fun x => initial (z x).setup (z x).c (z x).n (z x).k) := by
  refine ⟨⟨V19ProbeProofEndpoint.suite.twistMachine.plain,fun _ => rfl⟩,?_⟩
  have Z : Computes r u (fun x => List.ofFn (V19EmitProofRepeat.zero ((z x).w+1))) :=
    (V19RoutineProofBit.uniformBits S.input S.y false).output (fun _ => (List.ofFn_const _ false).symm)
  exact join S.input (literals S.input Z)
    (join S.input (read S S.fourierPos) (one S.input (output_code S)))

variable (L : Num r u (fun x => code (l x)))
include L in
theorem clear_label : Feed r u (fun x =>
    clearLabel (z x).p (z x).j (z x).w (z x).c (z x).n (z x).k (l x)) :=
  ⟨⟨V19ProbeProofEndpoint.suite.zeroMachine.enabled,fun _ => rfl⟩,
    control S.input true L (choice_code S) (read S S.activePos)⟩

include L in
theorem clear_choice : Feed r u (fun x =>
    clearChoice (z x).p (z x).j (z x).w (z x).c (z x).n (z x).k (l x)) :=
  ⟨⟨V19ProbeProofEndpoint.suite.zeroMachine.enabled,fun _ => rfl⟩,
    control S.input false L (constant S.input false) (read S S.selectorPos)⟩

include L in
theorem clear_row : Feed r u (fun x =>
    clearRow (z x).p (z x).j (z x).w (z x).c (z x).n (z x).k (l x)) :=
  ⟨⟨V19ProbeProofEndpoint.suite.zeroMachine.enabled,fun _ => rfl⟩,
    control S.input false L (constant S.input false) (read S S.probePos)⟩

include L in
theorem twist : Feed r u (fun x =>
    testTwist (z x).setup (z x).c (z x).n (z x).k (l x)) :=
  ⟨⟨V19ProbeProofEndpoint.suite.twistMachine.enabled,fun _ => rfl⟩,
    control S.input false L (constant S.input false) (join S.input (read S S.targetPos)
      (join S.input (read S S.probePos) (one S.input (output_code S))))⟩

include L in
theorem projection (G : Goal r u z o) : Feed r u (fun x =>
    check (z x).setup (z x).c (z x).n (z x).k (o x) (l x)) :=
  ⟨⟨V19ProbeProofEndpoint.suite.projectionMachine.enabled,fun _ => rfl⟩,
    control S.input false L (choice_code S) (pack S.input S.total (pack S.input S.flips
      (join S.input G (join S.input (read S S.rowPos)
        (join S.input (read S S.serialPos) (one S.input (output_code S)))))))⟩

theorem scratch : Num r u (fun x => (z x).pad) := by
  have F := constant (d := fun x => (z x).δ) S.input false
  have a := (vote S).cost S.input
  have b := (compare S).cost S.input
  have c := (clear_label S F).cost S.input
  have d := (clear_choice S F).cost S.input
  have e := (clear_row S F).cost S.input
  have f := (first S).cost S.input
  have g := (twist S F).cost S.input
  have h := (projection S F (remembered S)).cost S.input
  exact plus S.input (plus S.input (plus S.input (plus S.input
    (plus S.input (plus S.input (plus S.input a b) c) d) e) f) g) h

theorem wires : Num r u (fun x => (z x).q) := plus S.input S.data (scratch S)

end
end OwfCommit.V19EmitProofFeed
