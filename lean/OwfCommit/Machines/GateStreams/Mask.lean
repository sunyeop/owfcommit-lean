import OwfCommit.Machines.GateStreams.Dictionary

/-! Compute one selection bit per dictionary entry. Taking the first occurrence avoids any uniqueness assumption on the enumeration. -/
namespace OwfCommit.GateStreamCodeMask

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
open GateStreamCodeCommands (Byte one cons flat substitute cnot toffoli)
open GateStreamCodeNative (rotate lifted)
open AdaptiveInstructionLayerDictionary (instructions)
open AdaptiveOpcode (Count)
open VerifierInputWalk (Steps)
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
    mark p (rawStep s) = List.ofFn (AdaptiveInstructionLayer.oneHot (AdaptiveOpcode.index s)) := by
  unfold mark
  congr 1
  funext j
  simp only [AdaptiveInstructionLayer.oneHot,Fin.ext_iff]
  rfl

theorem code_inj : Function.Injective encodeStep := by
  intro a b h
  have g := congrArg (fun v => peek (v ++ [])) h
  simp only [VerifierInputField.peek_ok] at g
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
    apply WordAlgorithmList.collect input L
    intro Y p w i h U _ E
    exact WordAlgorithmPredicate.not h (words h E (U.seq (S.restrict p)))
  exact numEq (prefixLen input K) (fun _ => location ..)

theorem extent (input : Fits r u) (Q : Computes r u (digits q)) :
    Computes r u (digits fun x => Count (q x)) :=
  numEq (WordAlgorithmSequence.count input (GateStreamCodeDictionary.physical input Q))
    (fun _ => List.length_map _)

theorem setBit (input : Fits r u) (Q : Computes r u (digits q)) (S : Byte r u s) :
    Computes r u (fun x => mark (q x) (s x)) := by
  have m := extent input Q
  have K := lookup input (GateStreamCodeDictionary.physical input Q) S
  exact bits input m (g := fun x i => decide (i.val = (dictionary (q x)).idxOf (s x)))
    (natEq (room input m) (GateArithmeticTable.index input m) (lift input m K))

theorem zero (input : Fits r u) (Q : Computes r u (digits q)) :
    Computes r u (fun x => idle (q x)) := by
  have m := extent input Q
  apply (bits input m (g := fun _ _ => false) (literal (room input m) [false])).output
  intro x
  simp [idle,List.ofFn_const]

theorem line (input : Fits r u) (Q : Computes r u (digits q)) (L : Commands r u l)
    (A : Computes r u (digits a)) : Computes r u (fun x => row (q x) (l x) (a x)) := by
  have test := natLt input A (WordAlgorithmSequence.count input L)
  apply branch input test
  · let p := fun x : {x // a x < (l x).length} => x.val
    have h := input.restrict p
    have e := WordAlgorithmSequence.get (e := fun _ => encodeStep) (l := fun x => l (p x))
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
    (line h (lift input N Q) (l := fun i : Range n => l i.1) ((WordAlgorithmPair.tail h).seq (L.restrict p))
      (GateArithmeticTable.index input N))

end OwfCommit.GateStreamCodeMask
