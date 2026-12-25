import V19HonestProofGrid
import V19HonestProofMeasure
import V19HashProofEval

/-! Compute all public widths used by a copy and by the stopped protocol on the original stack machine. -/
namespace OwfCommit.V19HonestProofPrograms

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FairTapeMachine (WidthCode WidthProgram)
open V19CircuitProofTable (room lift index source extended)
open V19RoutineProofSum (logTwo numEq testLt modulo)
open V19Parameters V19HonestProofLevels V19HonestProofSeeds
open V19HonestProofMaximum (usage maxSender)
open V19HonestProofCalendar (rowBits exchange coins charge line phase)
open V19HonestProofCompute V19HonestProofGrid
open V19HonestProofMeasure (grid repeats measure exchanges)
open V19PublicKey V19IndexedWireHash
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n : X → ℕ} {u : X → Word} {d : ℕ → ℕ}
    {F : NativeTargetHash.Family} {I : Index F} (f : FunctionFamily d)

local notation "A" => V19Grid.schedule I.wire f
local notation "P" => V19PublicTheorem.protocol I.wire f

abbrev Has (r : X → ℕ) (u : X → Word) (n : X → ℕ) (g : ℕ → ℕ) :=
  Computes r u (digits fun x => g (n x))

structure Calendar (I : Index F) (f : FunctionFamily d) (r : X → ℕ) (u : X → Word) (n : X → ℕ) : Prop where
  root : Has r u n (V19Grid.schedule I.wire f).inputPred
  first : Has r u n (V19Grid.schedule I.wire f).firstRounds
  second : Has r u n (V19Grid.schedule I.wire f).secondRounds
  sender : Has r u n (V19Grid.schedule I.wire f).treeSender
  receiver : Has r u n (V19Grid.schedule I.wire f).treeReceiver
  sendWidth : Has r u n (V19Grid.schedule I.wire f).copies.senderWidth
  recvWidth : Has r u n (V19Grid.schedule I.wire f).copies.receiverWidth
  components : Has r u n (V19Grid.schedule I.wire f).componentsPred
  repetitions : Has r u n (fun n => (V19Grid.schedule I.wire f).repetitionsPred n+1)
  count : Has r u n (V19Grid.schedule I.wire f).copies.count
  span : Has r u n (V19Grid.schedule I.wire f).copies.span
  total : Has r u n (V19PublicTheorem.protocol I.wire f).rounds
  sendCoins : Has r u n (V19PublicTheorem.protocol I.wire f).senderCoins
  recvCoins : Has r u n (V19PublicTheorem.protocol I.wire f).receiverCoins

theorem build (C : Code I) (W : WidthCode d) (input : Fits r u) (N : Computes r u (digits n)) :
    Calendar I f r u n := by
  have D := V19RoutineProofWidth.invoke W input N
  obtain ⟨key,w,_⟩ := V19HashProofEval.widths C input N
  have o := number input 1
  have z := number input 0
  have B := minus input w o
  have b : Has r u n (A).inputPred :=
    numEq B (fun x => (V19Grid.inputPred_eq I.wire f (n x)).symm)
  have L := plus input B o
  have gate := out input N z
  have turns := measure input N D L exchanges
  have fst : Has r u n (A).firstRounds :=
    numEq (testLt input gate N turns z) (fun x => (phases I.wire f (n x)).1.symm)
  have snd : Has r u n (A).secondRounds :=
    numEq fst (fun x => (phases I.wire f (n x)).2.symm)
  have S : Has r u n (A).treeSender :=
    numEq (testLt input gate N (V19HonestProofCompute.sender input N D L) z)
      (fun x => (treeTapes I.wire f (n x)).1.symm)
  have tape := measure input N D L V19HonestProofMeasure.receiver
  have R : Has r u n (A).treeReceiver :=
    numEq (testLt input gate N (plus input tape tape) z)
      (fun x => (treeTapes I.wire f (n x)).2.symm)
  have SW : Has r u n (A).copies.senderWidth :=
    numEq (plus input (plus input b o) (plus input (plus input b (number input 2)) S))
      (fun x => (sendWidth I.wire f (n x)).symm)
  have RW : Has r u n (A).copies.receiverWidth :=
    numEq (plus input key (plus input o R)) (fun x => (recvWidth I.wire f (n x)).symm)
  have c : Has r u n (A).componentsPred :=
    numEq (testLt input gate N (minus input (grid input N B) o) z)
      (fun x => (variants I.wire f (n x)).symm)
  have reps : Has r u n (fun n => (A).repetitionsPred n+1) :=
    numEq (repeats input N) (fun x => (V19Grid.repetitionCount I.wire f (n x)).symm)
  have cnt : Has r u n (A).copies.count := times input (plus input c o) reps
  have per : Has r u n (A).copies.span := plus input (plus input (plus input fst (number input 3)) snd) o
  have all : Has r u n (P).rounds :=
    numEq (testLt input gate N (times input cnt per) o) (fun x => (rounds I.wire f (n x)).symm)
  exact ⟨b,fst,snd,S,R,SW,RW,c,reps,cnt,per,all,plus input c (times input cnt SW),times input cnt RW⟩

end OwfCommit.V19HonestProofPrograms
