import OwfCommit.Simulation.QueryCompiler.Response
import OwfCommit.Simulation.Randomness.Compute
import OwfCommit.Simulation.RoundSchedule.Schedule

/-! Specialize the exact sender and response routines to the public
scheduler's fixed draw, including its contiguous fair-tape encoding. -/
namespace OwfCommit.VerifierQueryDraw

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
open VerifierQuerySender (Tapes)
open VerifierQueryHistory (Stored)
open VerifierQueryWire (phase)
open HonestImplementationWire (Implementation)
open RoundScheduleControl (Draw)
open RoundSchedule (draw)
open WordAlgorithmFind (Found)

structure Available {X : Type} (r : X → ℕ) (u : X → Word) {P : BitProtocol}
    {J : X → Round} (D : ∀ x, Draw P (J x)) : Prop where
  guess : Bit r u (fun x => (D x).guess)
  perm : Permutation r u (fun x => (D x).perm)
  tapes : Tapes r u (J := J) (P := P) (fun x => (D x).tapes)

variable {P : BitProtocol} {X : Type} {r : X → ℕ} {u m : X → Word}
    {J : X → Round} {D : ∀ x, Draw P (J x)} {hist : ∀ x, History (J x).h}
    {i : ∀ x, Fin (entries (J x).h)} {t : X → Transcript}

theorem extract {v : ∀ x, Bits (SimulatorCoinsBits.width P (J x).n (J x).h)}
    (input : Fits r u) (scale : Poly r (fun x => (J x).size))
    (R : Computes r u (fun x => RoundInput.input (J x)))
    (S : Computes r u (digits fun x => P.senderCoins (J x).n))
    (V : Computes r u (fun x => List.ofFn (v x))) :
    Available r u (fun x => draw P (J x) (v x)) := by
  have H := R.compose (f := J) RoundInputCodeInput.vertices scale
  have N := R.compose (f := J) RoundInputCodeInput.parameter scale
  obtain ⟨A,B,C⟩ := SimulatorCoinsCompute.extract P (x := v) input N H S V
  exact ⟨A,B,C⟩

theorem Available.restrict (A : Available r u D) {Y : Type} (p : Y → X) :
    Available (fun y => r (p y)) (fun y => u (p y)) (fun y => D (p y)) :=
  ⟨A.guess.restrict p,A.perm.restrict p,Computes.restrict A.tapes (fun j : Range
    (fun y => entries (J (p y)).h) => ⟨p j.1,j.2⟩)⟩

theorem Available.rebase (A : Available r u D) {Y : Type} (p : Y → X) {v : Y → Word}
    (input : Fits (fun y => r (p y)) v)
    (V : Computes (fun y => r (p y)) v (fun y => u (p y)))
    (N : Computes (fun y => r (p y)) v (digits fun y => entries (J (p y)).h)) :
    Available (fun y => r (p y)) v (fun y => D (p y)) := by
  have B := A.restrict p
  refine ⟨V.seq B.guess,V.seq B.perm,?_⟩
  have U := (WordAlgorithmPair.tail (room input N)).seq (V.restrict
    (fun j : Range (fun y => entries (J (p y)).h) => j.1))
  exact (WordAlgorithmPair.mk (room input N) (GateArithmeticTable.index input N) U).seq B.tapes

theorem incoming (E : Implementation P) (input : Fits r u) (scale : Poly r (fun x => (J x).size))
    (R : Computes r u (fun x => RoundInput.input (J x))) (A : Available r u D)
    (I : Computes r u (digits fun x => (i x).val)) (C : WordAlgorithmHistory.History r u t) :
    Computes r u (fun x => (D x).incoming (i x) (t x)) :=
  VerifierQuerySender.incoming (J := J) (π := fun x => (D x).perm)
    (tapes := fun x => (D x).tapes) (i := i) E input scale R A.perm A.guess A.tapes I C

theorem message (E : Implementation P) (input : Fits r u) (scale : Poly r (fun x => (J x).size))
    (R : Computes r u (fun x => RoundInput.input (J x))) (A : Available r u D)
    (H : Stored r u hist) : Computes r u (fun x => (D x).message (hist x)) :=
  VerifierQueryResponse.message (J := J) (π := fun x => (D x).perm)
    (tapes := fun x => (D x).tapes) (hist := hist) E input scale R A.perm A.tapes A.guess H

theorem replyPhase {j : X → ℕ} (input : Fits r u)
    (I : Computes r u (digits j)) (C : WordAlgorithmHistory.History r u t)
    (M : Computes r u m) :
    Found r u (fun _ => phase) (fun x => some (.reply (j x) (t x) (m x))) :=
  cat input (literal input [true,false,false])
    (cat input (cat input (VerifierQueryBinary.numberField input I)
      (VerifierQueryBinary.transcript input C)) (wrap input M))

theorem deliverPhase (input : Fits r u) (M : Computes r u m) :
    Found r u (fun _ => phase) (fun x => some (.deliver (m x))) :=
  cat input (literal input [true,true,false]) (wrap input M)

theorem reply (E : Implementation P) (input : Fits r u) (scale : Poly r (fun x => (J x).size))
    (R : Computes r u (fun x => RoundInput.input (J x))) (A : Available r u D)
    (I : Computes r u (digits fun x => (i x).val)) (C : WordAlgorithmHistory.History r u t)
    (H : Stored r u hist) :
    Computes r u (fun x => (request (J x) (hist x)
      (.reply (i x).val (t x) ((D x).incoming (i x) (t x)))).encode) :=
  VerifierQueryWire.reply (J := J) (hist := hist) input scale R H I C
    (incoming (i := i) E input scale R A I C)

theorem terminal (E : Implementation P) (input : Fits r u) (scale : Poly r (fun x => (J x).size))
    (R : Computes r u (fun x => RoundInput.input (J x))) (A : Available r u D)
    (H : Stored r u hist) :
    Computes r u (fun x => (request (J x) (hist x) (.deliver ((D x).message (hist x)))).encode) :=
  VerifierQueryWire.deliver (J := J) (hist := hist) input scale R H
    (message (hist := hist) E input scale R A H)

end OwfCommit.VerifierQueryDraw
