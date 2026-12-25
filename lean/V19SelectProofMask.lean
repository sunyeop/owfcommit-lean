import V19SelectProofDictionary

/-! Compute one selection bit per dictionary entry. Taking the first occurrence avoids any uniqueness assumption on the enumeration. -/
namespace OwfCommit.V19SelectProofMask

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofTable (room lift source extended)
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine Result)
open V19HonestProofBits (len width)
open V19RoutineProofPredicate (Checks branch natEq natLt iteWord transfer)
open V19RoutineProofSum (numEq)
open V19RoutineProofEqual (words)
open V19RoutineProofFrame (leading leading_pack)
open V19RoutineProofScan (prefixLen wrap project)
open V19RoutineProofSequence (serial chunk total cost Data)
open V19FiniteGateSet
open V19GateStream (Block rawStep encodeStep encodeWord)
open SimulatorCost (Step)
open V19DecodeProofField (tag flag after gate peek first suffix unary)
open V19DecodeProofList (Commands)
open V19RoutineProofGather (gather)
open V19RoutineProofList (concatenate)
open V19RoutineProofData (singleton)
open V19SelectProofCommands (Byte one cons flat substitute cnot toffoli)
open V19SelectProofNative (rotate lifted)
open V19AdaptiveInstructionLayerDictionary (instructions)
open V19AdaptiveOpcode (Count)
open V19DecodeProofWalk (Steps)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def dictionary (q : ℕ) := (instructions q).map rawStep

def mark (q : ℕ) (s : RawStep) : Word :=
  List.ofFn (fun j : Fin (Count q) => decide (j.val = (dictionary q).idxOf s))

def idle (q : ℕ) := List.replicate (Count q) false

def row (q : ℕ) (l : List RawStep) (i : ℕ) :=
  if h : i < l.length then mark q (l.get ⟨i,h⟩) else idle q

def tape (q m : ℕ) (l : List RawStep) :=
  (List.finRange m).flatMap (fun i => row q l i.val)

theorem width (q : ℕ) (l : List RawStep) (i : ℕ) : (row q l i).length = Count q := by
  unfold row
  split <;> simp [mark,idle]

theorem tape_length (q m : ℕ) (l : List RawStep) : (tape q m l).length = m * Count q := by
  rw [tape,List.length_flatMap]
  simp [width]

theorem found {p : ℕ} (s : Step gates (2^p)) :
    mark p (rawStep s) = List.ofFn (V19AdaptiveInstructionLayer.oneHot (V19AdaptiveOpcode.index s)) := by
  unfold mark
  congr 1
  funext j
  simp only [V19AdaptiveInstructionLayer.oneHot,Fin.ext_iff]
  rfl

theorem code_inj : Function.Injective encodeStep := by
  intro a b h
  have g := congrArg (fun v => peek (v ++ [])) h
  simp only [V19DecodeProofField.peek_ok] at g
  exact g

theorem location (l : List RawStep) (s : RawStep) :
    leading (l.flatMap (fun a => [decide (encodeStep a ≠ encodeStep s)])) = l.idxOf s := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases eq : a = s
    · subst a; simp [leading]
    · simp [code_inj.eq_iff,eq,leading] at ih ⊢
      exact ih

variable {X : Type} {r n q a b c : X → ℕ} {u v : X → Word}
    {f : X → Bool} {l : X → List RawStep} {s : X → RawStep}

theorem lookup (input : Fits r u) (L : Commands r u l) (S : Byte r u s) :
    Computes r u (digits fun x => (l x).idxOf (s x)) := by
  have K : Computes r u (fun x =>
      (l x).flatMap (fun a => [decide (encodeStep a ≠ encodeStep (s x))])) := by
    apply V19RoutineProofList.collect input L
    intro Y p w i h U _ E
    exact V19RoutineProofPredicate.not h (words h E (U.seq (S.restrict p)))
  exact numEq (prefixLen input K) (fun _ => location ..)

theorem extent (input : Fits r u) (Q : Computes r u (digits q)) :
    Computes r u (digits fun x => Count (q x)) :=
  numEq (V19RoutineProofSequence.count input (V19SelectProofDictionary.physical input Q))
    (fun _ => List.length_map _)

theorem setBit (input : Fits r u) (Q : Computes r u (digits q)) (S : Byte r u s) :
    Computes r u (fun x => mark (q x) (s x)) := by
  have m := extent input Q
  have K := lookup input (V19SelectProofDictionary.physical input Q) S
  exact bits input m (g := fun x i => decide (i.val = (dictionary (q x)).idxOf (s x)))
    (natEq (room input m) (V19CircuitProofTable.index input m) (lift input m K))

theorem zero (input : Fits r u) (Q : Computes r u (digits q)) :
    Computes r u (fun x => idle (q x)) := by
  have m := extent input Q
  apply (bits input m (g := fun _ _ => false) (literal (room input m) [false])).output
  intro x
  simp [idle,List.ofFn_const]

theorem line (input : Fits r u) (Q : Computes r u (digits q)) (L : Commands r u l)
    (A : Computes r u (digits a)) : Computes r u (fun x => row (q x) (l x) (a x)) := by
  have test := natLt input A (V19RoutineProofSequence.count input L)
  apply branch input test
  · let p := fun x : {x // a x < (l x).length} => x.val
    have h := input.restrict p
    have e := V19RoutineProofSequence.get (e := fun _ => encodeStep) (l := fun x => l (p x))
      (i := fun x => ⟨a (p x),x.property⟩) h (L.restrict p) (A.restrict p)
    apply (setBit h (Q.restrict p) (s := fun x => (l (p x)).get ⟨a (p x),x.property⟩) e).output
    intro x
    simp only [row,dite_eq_left x.property,p]
  · let p := fun x : {x // ¬a x < (l x).length} => x.val
    exact (zero (input.restrict p) (Q.restrict p)).output (by
      intro x
      simp only [row,dite_eq_right x.property,p])

theorem record (input : Fits r u) (Q : Computes r u (digits q)) (N : Computes r u (digits n))
    (L : Commands r u l) : Computes r u (fun x => tape (q x) (n x) (l x)) := by
  let p := fun i : Range n => i.1
  have h := room input N
  exact table input N (f := fun x i => row (q x) (l x) i.val)
    (line h (lift input N Q) (l := fun i : Range n => l i.1) ((V19RoutineProofPair.tail h).seq (L.restrict p))
      (V19CircuitProofTable.index input N))

end OwfCommit.V19SelectProofMask
