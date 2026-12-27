import OwfCommit.Simulation.QueryCompiler.Graph
import OwfCommit.Protocol.HonestImplementation.Wire

/-! Build a genuine finite machine input for a sender or opening operation.
Each invocation is charged at the length of that exact input. -/
namespace OwfCommit.VerifierQuerySender

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift source extended)
open WordAlgorithmSum (logTwo numEq testLt modulo)
open GateArithmeticPacket (cat)
open WordAlgorithmPredicate (Checks natEq natLt iteWord transfer)
open WordAlgorithmScan (wrap project)
open WordAlgorithmTrace (record)
open WordAlgorithmSequence (Data serial)
open HonestImplementationCases (Bit)
open NPRowCodec (encodeNat encodeTranscript)
open HamiltonianProtocol MatrixGuess GuessCircuitCost
open AdaptiveVerifierProgram (History request)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open VerifierQueryEdge (Permutation)
open HonestImplementationWire (Implementation)
open SimulatorCoinsTrial (graph)

variable {P : BitProtocol} {X : Type} {r n : X → ℕ} {u : X → Word}
    {t : X → Transcript} {b : X → Bool} {z : ∀ x, Bits (P.senderCoins (n x))}

theorem packet (input : Fits r u) (N : Computes r u (digits n))
    (T : WordAlgorithmHistory.History r u t) (B : Bit r u b)
    (Z : Computes r u (fun x => List.ofFn (z x))) :
    Computes r u (fun x => HonestImplementationWire.encode (n x) (t x) (b x) (List.ofFn (z x)) []) :=
  WordAlgorithmPair.mk input N (cat input (cat input (wrap input T) (wrap input Z)) B)

theorem send (E : Implementation P) (input : Fits r u) (N : Computes r u (digits n))
    (T : WordAlgorithmHistory.History r u t) (B : Bit r u b)
    (Z : Computes r u (fun x => List.ofFn (z x))) :
    Computes r u (fun x => P.send (n x) (b x) (z x) (t x)) := by
  have D := packet (P := P) (n := n) (z := z) input N T B Z
  have S := fits_of_computes D input
  exact D.seq (WordAlgorithmInvoke.computes E.send S S (fun x =>
    E.send_ok (n x) (b x) (z x) (t x)))

theorem reveal (E : Implementation P) (input : Fits r u) (N : Computes r u (digits n))
    (T : WordAlgorithmHistory.History r u t) (B : Bit r u b)
    (Z : Computes r u (fun x => List.ofFn (z x))) :
    Computes r u (fun x => P.openBit (n x) (b x) (z x) (t x)) := by
  have D := packet (P := P) (n := n) (z := z) input N T B Z
  have S := fits_of_computes D input
  exact D.seq (WordAlgorithmInvoke.computes E.opening S S (fun x =>
    E.opening_ok (n x) (b x) (z x) (t x)))

abbrev Tapes {X : Type} (r : X → ℕ) (u : X → Word) {P : BitProtocol} {J : X → Round}
    (tapes : ∀ x, TapeVector P (J x).n (J x).h) :=
  Given r u (fun x => entries (J x).h)
    (fun x i => List.ofFn (tapes x ((edgeOrder (J x).h).get i)))

variable {J : X → Round} {π : ∀ x, Relabeling (J x).h}
    {i : ∀ x, Fin (entries (J x).h)} {g : X → Bool}
    {tapes : ∀ x, TapeVector P (J x).n (J x).h}

theorem fromTable {f : ∀ x, Fin (n x) → Word} {j : ∀ x, Fin (n x)}
    (input : Fits r u) (D : Given r u n f)
    (I : Computes r u (digits fun x => (j x).val)) :
    Computes r u (fun x => f x (j x)) :=
  (WordAlgorithmPair.mk input I (identity _ u)).seq
    (Computes.restrict D (fun x => (⟨x,j x⟩ : Range n)))

theorem tapeAt (input : Fits r u) (Z : Tapes r u (J := J) (P := P) tapes)
    (I : Computes r u (digits fun x => (i x).val)) :
    Computes r u (fun x => List.ofFn (tapes x ((edgeOrder (J x).h).get (i x)))) :=
  fromTable (j := i) input Z I

theorem incoming (E : Implementation P) (input : Fits r u) (scale : Poly r (fun x => (J x).size))
    (R : Computes r u (fun x => RoundInput.input (J x))) (T : Permutation r u π)
    (G : Bit r u g) (Z : Tapes r u (J := J) (P := P) tapes)
    (I : Computes r u (digits fun x => (i x).val)) (C : WordAlgorithmHistory.History r u t) :
    Computes r u (fun x =>
      let e := (edgeOrder (J x).h).get (i x)
      P.send (J x).n (graph (J x) (g x) (π x) e) (tapes x e) (t x)) := by
  have N := R.compose (f := J) RoundInputCodeInput.parameter scale
  have B := VerifierQueryGraph.bit (J := J) (i := i) input scale R T G I
  have V := tapeAt (P := P) (J := J) (i := i) (tapes := tapes) input Z I
  exact send (n := fun x => (J x).n) (z := fun x => tapes x ((edgeOrder (J x).h).get (i x)))
    E input N C B V

end OwfCommit.VerifierQuerySender
