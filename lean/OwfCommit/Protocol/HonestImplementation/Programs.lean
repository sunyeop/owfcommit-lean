import OwfCommit.Protocol.HonestImplementation.Grid
import OwfCommit.Protocol.HonestImplementation.Measure
import OwfCommit.Hashing.IndexedCircuit.Eval

/-! Compute all public widths used by a copy and by the stopped protocol on the original stack machine. -/
namespace OwfCommit.HonestImplementationPrograms

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open FairTapeMachine (WidthCode WidthProgram)
open GateArithmeticTable (room lift index source extended)
open WordAlgorithmSum (logTwo numEq testLt modulo)
open ThresholdParameters HonestImplementationLevels HonestImplementationSeeds
open HonestImplementationMaximum (usage maxSender)
open HonestImplementationCalendar (rowBits exchange coins charge line phase)
open HonestImplementationCompute HonestImplementationGrid
open HonestImplementationMeasure (grid repeats measure exchanges)
open PublicHashKey IndexedWireHash
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n : X → ℕ} {u : X → Word} {d : ℕ → ℕ}
    {F : NativeTargetHash.Family} {I : Index F} (f : FunctionFamily d)

local notation "A" => ProtocolGrid.schedule I.wire f
local notation "P" => PublicTheorem.protocol I.wire f

abbrev Has (r : X → ℕ) (u : X → Word) (n : X → ℕ) (g : ℕ → ℕ) :=
  Computes r u (digits fun x => g (n x))

structure Calendar (I : Index F) (f : FunctionFamily d) (r : X → ℕ) (u : X → Word) (n : X → ℕ) : Prop where
  root : Has r u n (ProtocolGrid.schedule I.wire f).inputPred
  first : Has r u n (ProtocolGrid.schedule I.wire f).firstRounds
  second : Has r u n (ProtocolGrid.schedule I.wire f).secondRounds
  sender : Has r u n (ProtocolGrid.schedule I.wire f).treeSender
  receiver : Has r u n (ProtocolGrid.schedule I.wire f).treeReceiver
  sendWidth : Has r u n (ProtocolGrid.schedule I.wire f).copies.senderWidth
  recvWidth : Has r u n (ProtocolGrid.schedule I.wire f).copies.receiverWidth
  components : Has r u n (ProtocolGrid.schedule I.wire f).componentsPred
  repetitions : Has r u n (fun n => (ProtocolGrid.schedule I.wire f).repetitionsPred n+1)
  count : Has r u n (ProtocolGrid.schedule I.wire f).copies.count
  span : Has r u n (ProtocolGrid.schedule I.wire f).copies.span
  total : Has r u n (PublicTheorem.protocol I.wire f).rounds
  sendCoins : Has r u n (PublicTheorem.protocol I.wire f).senderCoins
  recvCoins : Has r u n (PublicTheorem.protocol I.wire f).receiverCoins

theorem build (C : Code I) (W : WidthCode d) (input : Fits r u) (N : Computes r u (digits n)) :
    Calendar I f r u n := by
  have D := WordAlgorithmWidth.invoke W input N
  obtain ⟨key,w,_⟩ := IndexedHashCircuitEval.widths C input N
  have o := number input 1
  have z := number input 0
  have B := minus input w o
  have b : Has r u n (A).inputPred :=
    numEq B (fun x => (ProtocolGrid.inputPred_eq I.wire f (n x)).symm)
  have L := plus input B o
  have gate := out input N z
  have turns := measure input N D L exchanges
  have fst : Has r u n (A).firstRounds :=
    numEq (testLt input gate N turns z) (fun x => (phases I.wire f (n x)).1.symm)
  have snd : Has r u n (A).secondRounds :=
    numEq fst (fun x => (phases I.wire f (n x)).2.symm)
  have S : Has r u n (A).treeSender :=
    numEq (testLt input gate N (HonestImplementationCompute.sender input N D L) z)
      (fun x => (treeTapes I.wire f (n x)).1.symm)
  have tape := measure input N D L HonestImplementationMeasure.receiver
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
    numEq (repeats input N) (fun x => (ProtocolGrid.repetitionCount I.wire f (n x)).symm)
  have cnt : Has r u n (A).copies.count := times input (plus input c o) reps
  have per : Has r u n (A).copies.span := plus input (plus input (plus input fst (number input 3)) snd) o
  have all : Has r u n (P).rounds :=
    numEq (testLt input gate N (times input cnt per) o) (fun x => (rounds I.wire f (n x)).symm)
  exact ⟨b,fst,snd,S,R,SW,RW,c,reps,cnt,per,all,plus input c (times input cnt SW),times input cnt RW⟩

end OwfCommit.HonestImplementationPrograms
