import OwfCommit.Simulation.QueryCompiler.Endpoint
import OwfCommit.Simulation.QueryCompiler.Size
import OwfCommit.Protocol.HonestImplementation.Timing

/-! On histories and live prefixes with polynomial message bounds the
same query algorithms can be clocked by public round size alone. -/
namespace OwfCommit.VerifierQueryClock

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmPair (pack_len)
open WordAlgorithmSequence (serial total_ofFn serial_size cost)
open VerifierQueryPacket (Call Stage scale encode result stageCode tapes)
open VerifierQuerySize (limit traceLimit bound traceBound)
open HonestImplementationTiming (Protocol)
open UniformWordMachine (Machine)
open HamiltonianProtocol MatrixGuess GuessCircuitCost
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

noncomputable section

variable {P : BitProtocol} {J : Round}

structure Permitted (U B : Round → ℕ) (c : Call P) : Prop where
  lengths : ∀ e, (c.saved.commitments e).length ≤ P.rounds c.round.n
  messages : ∀ e p, p ∈ c.saved.commitments e →
    p.1.length ≤ U c.round ∧ p.2.length ≤ B c.round
  stopped : ∀ i m, c.saved.stopped = some (i,m) → i < entries c.round.h ∧ m.length ≤ U c.round
  current : ∀ i t, c.stage = .reply i t →
    t.length ≤ P.rounds c.round.n ∧
    ∀ p, p ∈ t → p.1.length ≤ U c.round ∧ p.2.length ≤ B c.round

theorem tapeSize (D : RoundScheduleControl.Draw P J) :
    (serial id (tapes D)).length = entries J.h*(2*P.senderCoins J.n+2)+1 := by
  rw [serial_size,tapes,total_ofFn]
  simp [cost]

variable {U B : Round → ℕ}

theorem stageSize (c : Call P) (ok : Permitted U B c) :
    (stageCode c.stage).length ≤ entries c.round.h +
      traceLimit (U c.round) (B c.round) (P.rounds c.round.n) + 3 := by
  cases eq : c.stage with
  | reply i t =>
    obtain ⟨small,traffic⟩ := ok.current i t eq
    have h := traceBound t small traffic
    have := i.isLt
    rw [stageCode,List.length_cons,pack_len]
    omega
  | challenge | abort | deliver => change 3 ≤ _; omega

theorem size (E : Protocol P) (a : Poly Round.size U) (b : Poly Round.size B)
    {X : Type} (c : X → Call P) (ok : ∀ x, Permitted U B (c x)) :
    Fits (fun x => (c x).round.size) (fun x => encode (c x)) := by
  let j := fun x => (c x).round
  let r := fun x => (j x).size
  have A := a.restrict j
  have D := b.restrict j
  have N : Poly r (fun x => (j x).n) :=
    (WordAlgorithmJoin.size RoundInputCodeInput.roomFor RoundInputCodeInput.parameter).restrict j
  have H : Poly r (fun x => (j x).h) :=
    (WordAlgorithmJoin.size RoundInputCodeInput.roomFor RoundInputCodeInput.vertices).restrict j
  have K : Poly r (fun x => entries (j x).h) :=
    (WordAlgorithmJoin.size RoundInputCodeInput.roomFor (VerifierQueryBinary.count
      RoundInputCodeInput.roomFor RoundInputCodeInput.vertices)).restrict j
  have T : Poly r (fun x => P.senderCoins (j x).n) :=
    E.scale.sender.compose (a := fun x => (j x).n) N
  have L : Poly r (fun x => P.rounds (j x).n) :=
    E.scale.rounds.compose (a := fun x => (j x).n) N
  have frame {v : X → Word} (F : Fits r v) :
      Fits r (fun x => GraphWire.frame (v x)) :=
    (((const r 2).mul F).add (const r 1)).mono (fun _ => (GraphWire.frame_length _).le)
  have one := const r 1
  have two := const r 2
  have perm : Fits r (fun x => serial ones (PermutationIndexTable.tableOf (c x).draw.perm)) :=
    ((H.mul ((two.mul H).add two)).add one).mono (fun x => PermutationIndexTable.bound _)
  have Z : Fits r (fun x => serial id (tapes (c x).draw)) :=
    ((K.mul ((two.mul T).add two)).add one).mono (fun x => (tapeSize _).le)
  have S : Fits r (fun x => VerifierQueryHistory.encode (c x).saved) :=
    (VerifierQuerySize.poly K A D L).mono (fun x =>
      bound (c x).saved (ok x).lengths (ok x).messages (ok x).stopped)
  have G : Fits r (fun x => stageCode (c x).stage) :=
    ((K.add (VerifierQuerySize.tracePoly A D L)).add (const r 3)).mono
      (fun x => stageSize _ (ok x))
  have R := frame (RoundInputCodeInput.roomFor.restrict j)
  simp only [Fits,encode,List.length_append,List.length_cons]
  exact Poly.add R (Poly.add (frame perm) (Poly.add (frame Z) (Poly.add (frame S) (Poly.add G one))))

theorem machines (E : Protocol P) (a : Poly Round.size U) (b : Poly Round.size B) :
    ∃ M V : Machine, ∀ c : Call P, Permitted U B c →
      Outputs M c.round.size (encode c) (result c) ∧
      Outputs V c.round.size (encode c) (c.draw.message c.saved) := by
  let c := fun x : {x : Call P // Permitted U B x} => x.val
  let r := fun x => (c x).round.size
  have F := size E a b c (fun x => x.property)
  have S : Poly r (fun x => scale (c x)) := (self r).add F
  have Q := ((VerifierQueryEndpoint.query E.code).restrict c).raise S
  have R := ((VerifierQueryEndpoint.answer E.code).restrict c).raise S
  obtain ⟨M,hM⟩ := machine Q (fits_of_computes Q F)
  obtain ⟨V,hV⟩ := machine R (fits_of_computes R F)
  exact ⟨M,V,fun q h => ⟨hM ⟨q,h⟩,hV ⟨q,h⟩⟩⟩

end
end OwfCommit.VerifierQueryClock
