import OwfCommit.Circuits.Honest.HonestRepeats
import OwfCommit.Arguments.HonestArgumentCost

/-!
# Circuit sizes and the public random tape lengths of the graph argument

First generate both parties' precise random tape lengths from the public
statement alone. For the whole honest replay, account for the framing and
the repetition count as well. The wire bound for this circuit is polynomial
in the security parameter and the original statement and witness lengths.
-/

namespace OwfCommit.CircuitHonest

open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits plus number)
open WordAlgorithmMul (times)
open WordAlgorithmPair (pack pair pack_len)
open WordAlgorithmFields (fields fields_eq)
open WordAlgorithmScan (project)
open WordAlgorithmFlush (fits_of_computes)
open LengthNormalization (Secure)
open ProtocolConstructionEndpoint (protocol)
open UniformDirectedCompiler (Compiler)
open SimulatorCoinsBits (ranks)
open ArgumentReduction (Relation)
open HamiltonianProtocol
open GraphWire (frame)
open MatrixGuess (entries)
open SequentialSoundness (logSquaredRounds)
open ProtocolCost (Party)
open CircuitBoolean (Family)

set_option maxHeartbeats 600000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false

variable {R : Relation} {P : BitProtocol} {D : Compiler R}
    {d : ℕ → ℕ} {f : FunctionFamily d}

def randomCount (P : BitProtocol) (C : Compiler R) (a : Party) (w : ℕ × Message) :=
  HonestArgumentCost.randomBits C.toBinary.toReduction P a w.1 (w.2,[])

/-- The public random tape lengths used by the honest graph clocks can be
computed even on statements with no witness. -/
theorem random (S : Schedule P) (C : Compiler R) (a : Party) :
    Realizes (fun w : ℕ × Message => pack w.1 w.2) (digits (randomCount P C a)) := by
  let r := fun w : ℕ × Message => (pack w.1 w.2).length
  have h : Fits r (pair Prod.fst Prod.snd) := self _
  have N := WordAlgorithmPair.head h
  have X := WordAlgorithmPair.tail h
  have H := (ArgumentImplementationDirected.target C h N X).1
  have K := ArgumentImplementationCount.rounds h N
  have A := VerifierQueryBinary.count h H
  cases a with
  | prover =>
    exact realizes_iff.mpr (times h K (plus h (SimulatorCoinsCompute.compute_ranks h N H)
      (times h A (generated h N S.sender))))
  | verifier =>
    exact realizes_iff.mpr (times h K (plus h (number h 1)
      (times h A (generated h N S.receiver))))

private def framed (k : ℕ) := 2*k+1

private theorem framing {X : Type} {r a : X → ℕ} {u : X → Message}
    (h : Fits r u) (A : Computes r u (digits a)) :
    Computes r u (digits fun x => framed (a x)) :=
  plus h (times h (number h 2) A) (number h 1)

private theorem field_length {m w : ℕ} (v : Fin m → Message) (H : ∀ i, (v i).length = w) :
    (fields v).length = m * framed w := by
  rw [fields_eq,← WordAlgorithmGather.flat,WordAlgorithmGather.measure]
  simp [GraphWire.frame_length,H,framed]

private theorem tape_length {h w : ℕ} (v : Edge h → Bits w) :
    (Edges.tapes v).length = entries h * framed w :=
  field_length _ (fun _ => List.length_ofFn)

def coinWidth (P : BitProtocol) (n h : ℕ) :=
  framed (ranks n h) + (framed (entries h * framed (P.senderCoins n)) +
    (framed (entries h * framed (P.receiverCoins n)) + 1))

theorem Coins.input_length {n h : ℕ} (z : Coins P n h) :
    z.input.length = coinWidth P n h := by
  simp only [Coins.input,List.length_append,GraphWire.frame_length,List.length_ofFn,tape_length]
  rfl

abbrev Parameters := ℕ × Message × Message

def parameterWord (v : Parameters) := pack v.1 (frame v.2.1 ++ v.2.2)

def replayWidth (P : BitProtocol) (C : Compiler R) (v : Parameters) :=
  let width := coinWidth P v.1 (C.toBinary.toReduction.target v.1 v.2.1).vertices
  v.1 + ((framed v.2.1.length + (framed v.2.2.length +
    logSquaredRounds v.1 * framed width)) + 1)

/-- Compute the input length of the replay circuit without any random bits
or information about the outcome of the witness translation. -/
theorem width (S : Schedule P) (C : Compiler R) :
    Realizes parameterWord (digits (replayWidth P C)) := by
  let r := fun v => (parameterWord v).length
  let k := fun v : Parameters => frame v.2.1 ++ v.2.2
  have h : Fits r (pair Prod.fst k) := self _
  have N := WordAlgorithmPair.head h
  obtain ⟨X,W⟩ := project h (WordAlgorithmPair.tail h)
  have L := X.seq (WordAlgorithmLength.length (fits_of_computes X h))
  have M := W.seq (WordAlgorithmLength.length (fits_of_computes W h))
  have H := (ArgumentImplementationDirected.target C h N X).1
  have K := ArgumentImplementationCount.rounds h N
  have A := VerifierQueryBinary.count h H
  have U := SimulatorCoinsCompute.compute_ranks h N H
  have B := times h A (framing h (generated h N S.sender))
  have Y := times h A (framing h (generated h N S.receiver))
  have F := plus h (framing h U) (plus h (framing h B) (plus h (framing h Y) (number h 1)))
  have G := plus h (framing h L) (plus h (framing h M) (times h K (framing h F)))
  exact realizes_iff.mpr (plus h N (plus h G (number h 1)))

namespace Repetitions

variable (q : Repetitions P D)

def params : Parameters := (q.sample.n,q.sample.x,q.sample.w)

def size := q.sample.n + q.sample.x.length + q.sample.w.length

theorem input_length : q.input.length = replayWidth P D q.params := by
  rw [input,pack_len,List.length_append,List.length_append,
    GraphWire.frame_length,GraphWire.frame_length,field_length _ (fun i => (q.coins i).input_length)]
  rfl

theorem fits (S : Schedule P) : Fits (size (P := P) (D := D)) input := by
  let v := fun q : Repetitions P D => q.params
  let r := size (P := P) (D := D)
  have H : Fits r (fun q => parameterWord (v q)) := by
    apply (((const r 2).mul (self r)).add (const r 2)).mono
    intro q
    simp only [parameterWord,pack_len,List.length_append,GraphWire.frame_length,v,params,r,size]
    omega
  have A := WordAlgorithmJoin.size H
    (((realizes_iff.mp (width S D)).restrict v).raise H)
  exact A.mono (fun z => le_of_eq z.input_length)

/-- A single uniform family with a worst-case bound in terms of the
original input, covering all choices of coins and challenges. -/
theorem budget (hf : Secure f) (C : Compiler R) :
    ∃ A : Family, (∀ z : Repetitions (protocol hf) C, evaluate A z.input = z.output) ∧
      Poly (size (P := protocol hf) (D := C)) (fun z => A.wireCount z.input.length) :=
  (circuit hf C).budget (fits (schedule hf))

end Repetitions

end OwfCommit.CircuitHonest
