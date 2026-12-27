import OwfCommit.Circuits.Simulation.SimulatorMask
import OwfCommit.Machines.GateStreams.Commands

/-!
# Generating a full program using one uniform local enable test

Enumerate all gate types, triples of wire indices and both directions.
The validity check removes unused locations before invoking the enable
test. The worker receives the original classical query on every call.
All loops compile to bounded finite programs, including on empty widths
and empty sequences of sweeps.
-/
namespace OwfCommit.CircuitGates

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits size)
open WordAlgorithmRelease (literal)
open WordAlgorithmPredicate (Checks natEq branch)
open GateArithmeticTable (index lift room source extended)
open CircuitSimulatorMask (Access access_of_commands)
open GateStreamCodeCommands (Byte one flat)
open VerifierInputList (Commands)
open GateStream (encodeStep rawStep)
open FiniteGateSet

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {X : Type} {r n q : X → ℕ} {u : X → Word} {C : ∀ x, Circuit (q x)}

/-- A nested loop prepends its current index to the original input.
Local queries continue to use the same enable procedure. -/
theorem access_extend (input : Fits r u) (N : Computes r u (digits n)) (A : Access r u C) :
    Access (source n r) (extended n u) (fun i => C i.1) := by
  intro Y f p v k g b h growth data K G
  have rest := WordAlgorithmPair.tail (room input N)
  exact A (fun y => (f y).1) k g b h growth (data.seq ((rest.restrict f).raise growth)) K G

private def rawAt {w : ℕ} : Slot w → RawStep
  | (.h,i,_,_,b) => ⟨.h i,b⟩
  | (.t,i,_,_,b) => ⟨.t i,b⟩
  | (.x,i,_,_,b) => ⟨.x i,b⟩
  | (.cnot,i,j,_,b) => ⟨.cnot i j,b⟩
  | (.toffoli,i,j,k,b) => ⟨.toffoli i j k,b⟩

private theorem raw_location {w : ℕ} {s : Slot w} {a : Location w}
    (h : location s = some a) : rawAt s = rawStep (emit a) := by
  rw [← slot_of_location h]
  obtain ⟨g,b⟩ := a
  cases g <;> rfl

private def cell {w : ℕ} (e : Mask w) (s : Slot w) : List RawStep :=
  match location s with
  | none => []
  | some a => if e a.1 a.2 then [rawStep (emit a)] else []

private theorem all_cells {w : ℕ} (e : Mask w) (l : List (Slot w)) :
    (active e (l.filterMap location)).map rawStep = l.flatMap (cell e) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold active at *
    cases h : location a with
    | none => simp only [List.filterMap_cons,h,List.flatMap_cons,cell,List.nil_append,ih]
    | some g =>
      cases b : e g.1 g.2 <;>
        simp only [List.filterMap_cons,h,List.flatMap_cons,cell,List.filter_cons,b,
          Bool.false_eq_true,ite_false,ite_true,List.map_cons,List.nil_append,List.cons_append,ih]

section Cell

variable (input : Fits r u) (tag : Opcode) (b : Bool)
    (i j k : ∀ x, Fin (q x))
    (I : Computes r u (digits fun x => (i x).val))
    (J : Computes r u (digits fun x => (j x).val))
    (K : Computes r u (digits fun x => (k x).val))

include input I J K in
private theorem check_slot :
    Checks r u (fun x => (location (tag,i x,j x,k x,b)).isSome = true) := by
  have ij := natEq input I J
  have ik := natEq input I K
  have jk := natEq input J K
  have ni := WordAlgorithmPredicate.not input ij
  have nk := WordAlgorithmPredicate.not input ik
  have nj := WordAlgorithmPredicate.not input jk
  have single := WordAlgorithmPredicate.and input ij ik
  have pair := WordAlgorithmPredicate.and input ni jk
  have triple := WordAlgorithmPredicate.and input ni (WordAlgorithmPredicate.and input nk nj)
  cases tag
  · apply WordAlgorithmPredicate.transfer single
    intro x; simp [location,Fin.val_inj]
  · apply WordAlgorithmPredicate.transfer single
    intro x; simp [location,Fin.val_inj]
  · apply WordAlgorithmPredicate.transfer single
    intro x; simp [location,Fin.val_inj]
  · apply WordAlgorithmPredicate.transfer pair
    intro x; simp [location,Fin.val_inj]
  · apply WordAlgorithmPredicate.transfer triple
    intro x; simp [location,Fin.val_inj]

include input I J K in
private theorem code_slot :
    Byte r u (fun x => rawAt (tag,i x,j x,k x,b)) := by
  have inv : Computes r u (fun _ => [b]) := literal input [b]
  cases tag with
  | h => exact GateStreamCodeCommands.h input inv I
  | t => exact GateStreamCodeCommands.t input inv I
  | x => exact GateStreamCodeCommands.x input inv I
  | cnot => exact GateStreamCodeCommands.cnot input inv I J
  | toffoli => exact GateStreamCodeCommands.toffoli input inv I J K

include input I J K in
private theorem code_cell (A : Access r u C)
    (d : ∀ x, Fin (C x).depth) (D : Computes r u (digits fun x => (d x).val)) :
    Commands r u (fun x => cell ((C x).enabled (d x)) (tag,i x,j x,k x,b)) := by
  let s := fun x => (tag,i x,j x,k x,b)
  let Y := {x // (location (s x)).isSome = true}
  let f := fun y : Y => y.val
  apply branch input (check_slot input tag b i j k I J K)
  · let a := fun y : Y => (location (s y.val)).get y.property
    have ok (y : Y) : location (s (f y)) = some (a y) := (Option.some_get y.property).symm
    have H := Poly.restrict input f
    have W : Byte (r ∘ f) (u ∘ f) (fun y => rawStep (emit (a y))) :=
      ((code_slot input tag b i j k I J K).restrict f).output
        (fun y => congrArg encodeStep (raw_location (ok y)))
    have E := A f (fun y => d (f y)) (fun y => (a y).1) (fun y => (a y).2)
      H (self _) (identity _ _) (D.restrict f) W
    have Z : Commands (r ∘ f) (u ∘ f) (fun _ => []) := literal H [false]
    apply (WordAlgorithmBit.byBit H E (one H W) Z).output
    intro y
    change _ = WordAlgorithmSequence.serial encodeStep
      (cell ((C (f y)).enabled (d (f y))) (s (f y)))
    simp only [cell,ok y,apply_ite (WordAlgorithmSequence.serial encodeStep)]
  · let g := fun y : {x // ¬ (location (s x)).isSome = true} => y.val
    apply (literal (Poly.restrict input g) [false]).output
    intro y
    have bad : location (s (g y)) = none := by
      cases e : location (s (g y)) with
      | none => rfl
      | some a => exact (y.property (Option.isSome_iff_exists.mpr ⟨a,e⟩)).elim
    change [false] = WordAlgorithmSequence.serial encodeStep
      (cell ((C (g y)).enabled (d (g y))) (s (g y)))
    rw [cell,bad]
    rfl

end Cell

private theorem flat_product {α β : Type} (l : List α) (t : List β)
    (f : α × β → List RawStep) :
    (l ×ˢ t).flatMap f = l.flatMap (fun a => t.flatMap (fun b => f (a,b))) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.product_cons,List.flatMap_append,List.flatMap_map,ih,List.flatMap_cons]

private theorem fixed {α : Type} (input : Fits r u) {l : List α} {f : X → α → List RawStep}
    (body : ∀ a, Commands r u (fun x => f x a)) :
    Commands r u (fun x => l.flatMap (f x)) := by
  induction l with
  | nil => exact literal input [false]
  | cons a l ih => exact WordAlgorithmList.concatenate input (body a) ih

theorem sweep_commands (input : Fits r u) (Q : Computes r u (digits q))
    (A : Access r u C) (d : ∀ x, Fin (C x).depth)
    (D : Computes r u (digits fun x => (d x).val)) :
    Commands r u (fun x => (active ((C x).enabled (d x)) (wiring (q x))).map rawStep) := by
  have h₁ := room input Q
  have Q₁ := lift input Q Q
  have D₁ := lift input Q D
  have A₁ : Access (source q r) (extended q u) (fun i => C i.1) := access_extend input Q A
  have I := index input Q
  have h₂ := room h₁ Q₁
  have Q₂ := lift h₁ Q₁ Q₁
  have D₂ := lift h₁ Q₁ D₁
  have A₂ := fun {Y : Type} => access_extend (C := fun i => C i.1) h₁ Q₁ A₁ (Y := Y)
  have I₂ := lift h₁ Q₁ I
  have J := index h₁ Q₁
  have h₃ := room h₂ Q₂
  have D₃ := lift h₂ Q₂ D₂
  have A₃ := fun {Y : Type} => access_extend (C := fun i => C i.1.1) h₂ Q₂ A₂ (Y := Y)
  have I₃ := lift h₂ Q₂ I₂
  have J₃ := lift h₂ Q₂ J
  have K := index h₂ Q₂
  simp only [wiring,all_cells,slots,flat_product]
  apply fixed input
  intro tag
  apply flat input Q
  apply flat h₁ Q₁
  apply flat h₂ Q₂
  apply fixed h₃
  intro b
  exact code_cell (C := fun i => C i.1.1.1) h₃ tag b (fun a => a.1.1.2)
    (fun a => a.1.2) (fun a => a.2) I₃ J₃ K
    A₃ (fun a => d a.1.1.1) D₃

/-- Uniform bit access suffices for a single polynomial-time generator
of the complete execution word, including sweeps with many enabled gates. -/
theorem commands_of_access (input : Fits r u) (Q : Computes r u (digits q))
    (D : Computes r u (digits fun x => (C x).depth)) (A : Access r u C) :
    Commands r u (fun x => (C x).word.map rawStep) := by
  simp only [Circuit.word,lower,List.ofFn_eq_map,List.flatMap_map,List.map_flatMap]
  apply flat input D
  exact sweep_commands (room input D) (lift input D Q) (access_extend input D A)
    (fun i => i.2) (index input D)

/-- The public physical cost includes disabled locations. -/
theorem size_polynomial (input : Fits r u) (Q : Computes r u (digits q))
    (D : Computes r u (digits fun x => (C x).depth)) : Poly r (fun x => (C x).size) :=
  ((size input D).mul ((const r 10).mul (((size input Q).add (const r 1)).pow 3))).mono
    fun x => (C x).size_le

theorem access_place_iff (input : Fits r u) (Q : Computes r u (digits q))
    {w : ∀ x, VerifierInputWalk.Steps (q x)}
    (T : Computes r u (digits n)) (length : ∀ x, (w x).length ≤ n x) :
    Access r u (fun x => place (n x) (w x)) ↔
      Commands r u (fun x => (w x).map rawStep) := by
  refine ⟨fun A => ?_,access_of_commands n⟩
  exact (commands_of_access (C := fun x => place (n x) (w x)) input Q T A).output
    fun x => by simp only [place_word _ _ (length x)]

end OwfCommit.CircuitGates
