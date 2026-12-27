import OwfCommit.Simulation.VerifierInput.List

/-! Operations on streams of typed gate codes. Variable length substitutions are finite programs with polynomial bounds. -/
namespace OwfCommit.GateStreamCodeCommands

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift source extended)
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine Result)
open HonestImplementationBits (len width)
open WordAlgorithmPredicate (Checks branch natEq natLt iteWord transfer)
open WordAlgorithmSum (numEq)
open WordAlgorithmEqual (words)
open WordAlgorithmFrame (leading leading_pack)
open WordAlgorithmScan (prefixLen wrap project)
open WordAlgorithmSequence (serial chunk total cost Data)
open FiniteGateSet
open GateStream (Block rawStep encodeStep encodeWord)
open SimulatorCost (Step)
open VerifierInputField (tag flag after gate peek first suffix unary)
open VerifierInputList (Commands)
open WordAlgorithmGather (gather)
open WordAlgorithmList (concatenate)
open WordAlgorithmData (singleton)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n q a b c : X → ℕ} {u v : X → Word}
    {f : X → Bool} {l : X → List RawStep} {s : X → RawStep}

abbrev Byte (r : X → ℕ) (u : X → Word) (s : X → RawStep) := Computes r u (fun x => encodeStep (s x))

theorem h (input : Fits r u) (F : Computes r u (fun x => [f x]))
    (A : Computes r u (digits a)) :
    Byte r u (fun x => ⟨.h (a x),f x⟩) :=
  (cat input (cat input (literal input [false,false,false]) F)
    (cat input (unary input A) (literal input []))).output (fun _ => rfl)

theorem t (input : Fits r u) (F : Computes r u (fun x => [f x]))
    (A : Computes r u (digits a)) :
    Byte r u (fun x => ⟨.t (a x),f x⟩) :=
  (cat input (cat input (literal input [false,false,true]) F)
    (cat input (unary input A) (literal input []))).output (fun _ => rfl)

theorem x (input : Fits r u) (F : Computes r u (fun x => [f x]))
    (A : Computes r u (digits a)) :
    Byte r u (fun x => ⟨.x (a x),f x⟩) :=
  (cat input (cat input (literal input [false,true,false]) F)
    (cat input (unary input A) (literal input []))).output (fun _ => rfl)

theorem cnot (input : Fits r u) (F : Computes r u (fun x => [f x]))
    (A : Computes r u (digits a)) (B : Computes r u (digits b)) :
    Byte r u (fun x => ⟨.cnot (a x) (b x),f x⟩) :=
  (cat input (cat input (literal input [false,true,true]) F)
    (cat input (unary input A) (cat input (unary input B) (literal input [])))).output (fun _ => rfl)

theorem toffoli (input : Fits r u) (F : Computes r u (fun x => [f x]))
    (A : Computes r u (digits a)) (B : Computes r u (digits b)) (C : Computes r u (digits c)) :
    Byte r u (fun x => ⟨.toffoli (a x) (b x) (c x),f x⟩) :=
  (cat input (cat input (literal input [true,false,false]) F)
    (cat input (unary input A) (cat input (unary input B) (cat input (unary input C) (literal input []))))).output (fun _ => rfl)

theorem one (input : Fits r u) (S : Byte r u s) : Commands r u (fun x => [s x]) :=
  singleton (e := fun _ => encodeStep) (z := s) input S

theorem cons (input : Fits r u) (S : Byte r u s) (L : Commands r u l) :
    Commands r u (fun x => s x :: l x) :=
  WordAlgorithmSequence.push (a := s) input L S

theorem flat (input : Fits r u) (N : Computes r u (digits n))
    {f : ∀ x, Fin (n x) → List RawStep}
    (F : Commands (source n r) (extended n u) (fun i => f i.1 i.2)) :
    Commands r u (fun x => (List.finRange (n x)).flatMap (f x)) := by
  have K := WordAlgorithmData.many (e := fun _ => encodeStep) (a := f) input N F
  exact K.output (fun _ => congrArg (serial encodeStep) (WordAlgorithmGather.flat _))

theorem substitute (input : Fits r u) (L : Commands r u l) {g : X → RawStep → List RawStep}
    (D : ∀ {Y : Type} (p : Y → X) {v : Y → Word} {s : Y → RawStep},
      Fits (fun y => r (p y)) v → Computes (fun y => r (p y)) v (fun y => u (p y)) →
      Byte (fun y => r (p y)) v s →
      Commands (fun y => r (p y)) v (fun y => g (p y) (s y))) :
    Commands r u (fun x => (l x).flatMap (g x)) := by
  let m := fun x => (l x).length
  let p := fun i : Range m => i.1
  have N := WordAlgorithmSequence.count input L
  have h := room input N
  have U := WordAlgorithmPair.tail h
  have E := WordAlgorithmSequence.get h (l := fun i => l i.1) (e := fun _ => encodeStep)
    (i := fun i => i.2) (U.seq (L.restrict p)) (GateArithmeticTable.index input N)
  have H := WordAlgorithmData.many (e := fun _ => encodeStep)
    (a := fun x j => g x ((l x).get j)) input N
    (D p (s := fun i => (l i.1).get i.2) h U E)
  apply H.output
  intro x
  apply congrArg (serial encodeStep)
  change (List.ofFn (g x ∘ (l x).get)).flatten = (l x).flatMap (g x)
  rw [← List.map_ofFn,List.ofFn_get,List.flatMap_def]

theorem fixed {α : Type} (input : Fits r u) (items : List α) {g : α → X → RawStep}
    (G : ∀ i, Byte r u (g i)) : Commands r u (fun x => items.map (fun i => g i x)) := by
  induction items with
  | nil => exact literal input [false]
  | cons i l ih => exact cons input (G i) ih

end OwfCommit.GateStreamCodeCommands
