import OwfCommit.Simulation.QueryCompiler.Draw

/-! A concrete local call format. Its only inputs are the public round,
guess, permutation table, tapes, transcripts, and request stage. The
sender's next message and the terminal response are computed locally. -/
namespace OwfCommit.VerifierQueryPacket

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
open VerifierQueryHistory (Stored vectorGet)
open VerifierQueryDraw (Available)
open HonestImplementationWire (Implementation)
open RoundScheduleControl (Draw)
open AdaptiveVerifierQuery (Phase)
open PermutationIndexTable (tableOf)
open GraphWire (frame)

noncomputable section

inductive Stage (J : Round) where
  | reply (edge : Fin (entries J.h)) (current : Transcript)
  | challenge
  | abort
  | deliver

structure Call (P : BitProtocol) where
  round : Round
  draw : Draw P round
  saved : History round.h
  stage : Stage round

variable {P : BitProtocol} {J : Round}

def stageCode : Stage J → Word
  | .reply i t => true :: pack i.val (record t)
  | .challenge => [false,false,false]
  | .abort => [false,false,true]
  | .deliver => [false,true,false]

def session : Stage J → Option (Fin (entries J.h) × Transcript)
  | .reply i t => some (i,t)
  | _ => none

def phase (D : Draw P J) (H : History J.h) : Stage J → Phase
  | .reply i t => .reply i.val t (D.incoming i t)
  | .challenge => .challenge
  | .abort => .abort
  | .deliver => .deliver (D.message H)

def result (c : Call P) :=
  (request c.round c.saved (phase c.draw c.saved c.stage)).encode

def tapes (D : Draw P J) : List Word :=
  List.ofFn (fun i : Fin (entries J.h) => List.ofFn (D.tape i))

def encode (c : Call P) : Word :=
  frame (RoundInput.input c.round) ++
    (frame (serial ones (tableOf c.draw.perm)) ++
      (frame (serial id (tapes c.draw)) ++
        (frame (VerifierQueryHistory.encode c.saved) ++ c.draw.guess :: stageCode c.stage)))

def scale (c : Call P) := c.round.size + (encode c).length

variable {X : Type} {r : X → ℕ} {u : X → Word} {q : X → Call P}

structure Fields {X : Type} (r : X → ℕ) (u : X → Word) {P : BitProtocol} (q : X → Call P) : Prop where
  round : Computes r u (fun x => RoundInput.input (q x).round)
  draw : Available r u (fun x => (q x).draw)
  saved : Stored r u (fun x => (q x).saved)
  stage : Computes r u (fun x => stageCode (q x).stage)

theorem canonical (input : Fits r u) (bound : Poly r (fun x => (q x).round.size))
    (F : Fields r u q) : Computes r u (fun x => encode (q x)) := by
  have H := F.round.compose (f := fun x => (q x).round) RoundInputCodeInput.vertices bound
  have N := VerifierQueryBinary.count input H
  have Z := WordAlgorithmData.vector (e := fun _ => id)
    (b := fun x i => List.ofFn ((q x).draw.tape i)) input N F.draw.tapes
  exact cat input (wrap input F.round) (cat input (wrap input F.draw.perm)
    (cat input (wrap input Z) (cat input (wrap input F.saved) (cat input F.draw.guess F.stage))))

theorem unpack (input : Fits r u) (bound : Poly r (fun x => (q x).round.size))
    (C : Computes r u (fun x => encode (q x))) : Fields r u q := by
  unfold encode at C
  obtain ⟨R,Y⟩ := project input C
  obtain ⟨T,Y⟩ := project input Y
  obtain ⟨S,Y⟩ := project input Y
  obtain ⟨A,Y⟩ := project input Y
  have H := R.compose (f := fun x => (q x).round) RoundInputCodeInput.vertices bound
  have N := VerifierQueryBinary.count input H
  let p := fun i : Range (fun x => entries (q x).round.h) => i.1
  have D := room input N
  have L := (WordAlgorithmPair.tail D).seq (S.restrict p)
  have Z := vectorGet (X := Range (fun x => entries (q x).round.h))
    (n := fun i => entries (q (p i)).round.h) (e := fun _ => id)
    (v := fun i j => List.ofFn ((q (p i)).draw.tape j)) (j := fun i => i.2)
    D L (GateArithmeticTable.index input N)
  exact ⟨R,⟨HonestImplementationPeek.at_head input Y,T,Z⟩,A,drop input Y (number input 1)⟩

theorem Fields.restrict (F : Fields r u q) {Y : Type} (p : Y → X) :
    Fields (fun y => r (p y)) (fun y => u (p y)) (fun y => q (p y)) :=
  ⟨F.round.restrict p,F.draw.restrict p,F.saved.restrict p,F.stage.restrict p⟩

theorem session_iff {s : Stage J} {z : Fin (entries J.h) × Transcript} :
    session s = some z ↔ s = .reply z.1 z.2 := by
  rcases z with ⟨i,t⟩
  cases s <;> simp [session]

theorem isReply (input : Fits r u) (F : Fields r u q) :
    HonestImplementationCases.Some r u (fun x => session (q x).stage) := by
  apply (HonestImplementationPeek.at_head input F.stage).output
  intro x
  dsimp only
  cases (q x).stage <;> rfl

end
end OwfCommit.VerifierQueryPacket
