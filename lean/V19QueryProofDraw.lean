import V19QueryProofResponse
import V19DrawProofCompute
import V19ScheduleProofSchedule

/-! Specialize the exact sender and response routines to the public
scheduler's fixed draw, including its contiguous fair-tape encoding. -/
namespace OwfCommit.V19QueryProofDraw

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofTable (room lift source extended)
open V19RoutineProofSum (logTwo numEq testLt modulo)
open V19CircuitProofPacket (cat)
open V19RoutineProofPredicate (Checks natEq natLt iteWord transfer)
open V19RoutineProofScan (wrap project)
open V19RoutineProofTrace (record)
open V19RoutineProofSequence (Data serial)
open V19HonestProofCases (Bit)
open V19NPRowCodec (encodeNat encodeTranscript)
open HamiltonianProtocol MatrixGuess GuessCircuitCost
open V19AdaptiveVerifierProgram (History request)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open V19QueryProofEdge (Permutation)
open V19QueryProofSender (Tapes)
open V19QueryProofHistory (Stored)
open V19QueryProofWire (phase)
open V19HonestProofWire (Implementation)
open V19ScheduleProofControl (Draw)
open V19ScheduleProofSchedule (draw)
open V19RoutineProofFind (Found)

structure Available {X : Type} (r : X → ℕ) (u : X → Word) {P : BitProtocol}
    {J : X → Round} (D : ∀ x, Draw P (J x)) : Prop where
  guess : Bit r u (fun x => (D x).guess)
  perm : Permutation r u (fun x => (D x).perm)
  tapes : Tapes r u (J := J) (P := P) (fun x => (D x).tapes)

variable {P : BitProtocol} {X : Type} {r : X → ℕ} {u m : X → Word}
    {J : X → Round} {D : ∀ x, Draw P (J x)} {hist : ∀ x, History (J x).h}
    {i : ∀ x, Fin (entries (J x).h)} {t : X → Transcript}

theorem extract {v : ∀ x, Bits (V19DrawProofBits.width P (J x).n (J x).h)}
    (input : Fits r u) (scale : Poly r (fun x => (J x).size))
    (R : Computes r u (fun x => V19RoundInput.input (J x)))
    (S : Computes r u (digits fun x => P.senderCoins (J x).n))
    (V : Computes r u (fun x => List.ofFn (v x))) :
    Available r u (fun x => draw P (J x) (v x)) := by
  have H := R.compose (f := J) V19RoundProofInput.vertices scale
  have N := R.compose (f := J) V19RoundProofInput.parameter scale
  obtain ⟨A,B,C⟩ := V19DrawProofCompute.extract P (x := v) input N H S V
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
  have U := (V19RoutineProofPair.tail (room input N)).seq (V.restrict
    (fun j : Range (fun y => entries (J (p y)).h) => j.1))
  exact (V19RoutineProofPair.mk (room input N) (V19CircuitProofTable.index input N) U).seq B.tapes

theorem incoming (E : Implementation P) (input : Fits r u) (scale : Poly r (fun x => (J x).size))
    (R : Computes r u (fun x => V19RoundInput.input (J x))) (A : Available r u D)
    (I : Computes r u (digits fun x => (i x).val)) (C : V19RoutineProofHistory.History r u t) :
    Computes r u (fun x => (D x).incoming (i x) (t x)) :=
  V19QueryProofSender.incoming (J := J) (π := fun x => (D x).perm)
    (tapes := fun x => (D x).tapes) (i := i) E input scale R A.perm A.guess A.tapes I C

theorem message (E : Implementation P) (input : Fits r u) (scale : Poly r (fun x => (J x).size))
    (R : Computes r u (fun x => V19RoundInput.input (J x))) (A : Available r u D)
    (H : Stored r u hist) : Computes r u (fun x => (D x).message (hist x)) :=
  V19QueryProofResponse.message (J := J) (π := fun x => (D x).perm)
    (tapes := fun x => (D x).tapes) (hist := hist) E input scale R A.perm A.tapes A.guess H

theorem replyPhase {j : X → ℕ} (input : Fits r u)
    (I : Computes r u (digits j)) (C : V19RoutineProofHistory.History r u t)
    (M : Computes r u m) :
    Found r u (fun _ => phase) (fun x => some (.reply (j x) (t x) (m x))) :=
  cat input (literal input [true,false,false])
    (cat input (cat input (V19QueryProofBinary.numberField input I)
      (V19QueryProofBinary.transcript input C)) (wrap input M))

theorem deliverPhase (input : Fits r u) (M : Computes r u m) :
    Found r u (fun _ => phase) (fun x => some (.deliver (m x))) :=
  cat input (literal input [true,true,false]) (wrap input M)

theorem reply (E : Implementation P) (input : Fits r u) (scale : Poly r (fun x => (J x).size))
    (R : Computes r u (fun x => V19RoundInput.input (J x))) (A : Available r u D)
    (I : Computes r u (digits fun x => (i x).val)) (C : V19RoutineProofHistory.History r u t)
    (H : Stored r u hist) :
    Computes r u (fun x => (request (J x) (hist x)
      (.reply (i x).val (t x) ((D x).incoming (i x) (t x)))).encode) :=
  V19QueryProofWire.reply (J := J) (hist := hist) input scale R H I C
    (incoming (i := i) E input scale R A I C)

theorem terminal (E : Implementation P) (input : Fits r u) (scale : Poly r (fun x => (J x).size))
    (R : Computes r u (fun x => V19RoundInput.input (J x))) (A : Available r u D)
    (H : Stored r u hist) :
    Computes r u (fun x => (request (J x) (hist x) (.deliver ((D x).message (hist x)))).encode) :=
  V19QueryProofWire.deliver (J := J) (hist := hist) input scale R H
    (message (hist := hist) E input scale R A H)

end OwfCommit.V19QueryProofDraw
