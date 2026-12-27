import OwfCommit.Circuits.Frontier.HonestDevice

/-!
# Honest bit and string commitments in the external models

The online execution measures the appropriate circuit at each exchange.
Only its actual measured message is passed to the next call. A separate
static circuit receives the fixed tapes and computes the whole record.
The two routes give identical distributions including the opening witness.
-/

namespace OwfCommit.FrontierCircuit.Honest

open CircuitHonest (Trial Batch trialWidth batchWidth evaluate)
open WordAlgorithmGrowth (Poly self)
open WordAlgorithmCalc (Fits)
open WordAlgorithmTrace (record)
open WordAlgorithmFields (fields_eq)
open WordAlgorithmJoin (digits)
open StackProgramUnary (ones)
open GraphWire (frame)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 640000
set_option maxRecDepth 2500

variable {X : Type} {r : X → ℕ} {u v : X → Message}
    {P : BitProtocol} {m : ℕ → ℕ}

namespace Program

def of_realizes (fit : Fits r u) (run : CircuitHonest.Realizes u v) :
    Program r u v := of_execution (Execution.of_realizes fit run)

def of_bounded (run : CircuitHonest.Bounded r u v) : Program r u v :=
  of_execution (by
    obtain ⟨A,h,b⟩ := run
    obtain ⟨M⟩ := Engine.exists_for A
    have fit : Fits r u := b.mono (fun x => (Nat.le_succ _).trans (packet_le A _))
    exact ⟨⟨A,M,fit,h⟩⟩)

end Program

/-- Supply both the protocol's delimited calendar and ordinary unary
length generation. The second input has exactly n ones, including at 0. -/
structure Calendar (m : ℕ → ℕ) where
  original : Program id GateStream.unary (digits m)
  unary : Program id ones (digits m)

def calendar (h : CircuitHonest.Width m) : Calendar m := by
  have room : Fits (id : ℕ → ℕ) ones := WordAlgorithmJoin.fit.mpr (self id)
  have regular : CircuitHonest.Realizes ones (digits m) := by
    rw [realizes_iff_tm,show (fun x => (ones x).length) = id from funext fun _ => List.length_replicate]
    exact (public_iff m).mpr h
  exact ⟨Program.of_realizes (ArgumentImplementationJobs.unary_room id) h,Program.of_realizes room regular⟩

namespace Hardware

variable (U : Hardware P) (z : Trial P)

def exchange (t : Transcript) : PMF Transcript :=
  (U.measure (.send z.n z.bit z.sender t)).bind fun w =>
    (U.measure (.reply z.n z.receiver t w)).map fun a => t ++ [(w,a)]

theorem exchange_eq (t : Transcript) : U.exchange z t = PMF.pure (z.step t) := by
  rw [exchange,U.correct_law,PMF.pure_bind,U.correct_law,PMF.pure_map]
  rfl

def evolve : ℕ → PMF Transcript
  | 0 => PMF.pure []
  | j+1 => (evolve j).bind (U.exchange z)

theorem evolve_eq (j : ℕ) : U.evolve z j = PMF.pure (z.trace j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [evolve,ih,PMF.pure_bind,U.exchange_eq,z.trace_next]

def checked : PMF (Message × Bool) :=
  (U.evolve z (P.rounds z.n)).bind fun t =>
    (U.measure (.opening z.n z.bit z.sender t)).bind fun w =>
      (U.measure (.verify z.n t z.bit w)).map fun b =>
        (frame (record t) ++ frame w ++ b,b.headD false)

theorem checked_eq : U.checked z = PMF.pure (z.output,z.accepted) := by
  rw [checked,U.evolve_eq,PMF.pure_bind,U.correct_law,PMF.pure_bind,U.correct_law,PMF.pure_map]
  rfl

def sequence : List (Trial P) → PMF (Message × Bool)
  | [] => PMF.pure ([],true)
  | a::l => (U.checked a).bind fun h =>
    (sequence l).map fun t => (frame h.1 ++ t.1,h.2 && t.2)

theorem sequence_eq (l : List (Trial P)) :
    U.sequence l = PMF.pure (l.flatMap (fun a => frame a.output),l.all Trial.accepted) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [sequence,U.checked_eq,PMF.pure_bind,ih,PMF.pure_map]
    rfl

def batch (b : Batch P m) : PMF Message :=
  (U.sequence (List.ofFn b.atIndex)).map fun o => o.1 ++ [o.2]

theorem batch_eq (b : Batch P m) : U.batch b = PMF.pure b.output := by
  have flags : (List.ofFn b.atIndex).all Trial.accepted = b.accepted := by
    rw [← b.all_eq]
    change _ = (List.ofFn (Trial.accepted ∘ b.atIndex)).all id
    rw [← List.map_ofFn,List.all_map]
    rfl
  rw [batch,U.sequence_eq,PMF.pure_map]
  dsimp only
  rw [flags,Batch.output,fields_eq,List.ofFn_eq_map,List.flatMap_map]

end Hardware

structure CommitmentCode (P : BitProtocol) where
  calls : Hardware P
  rounds : Calendar P.rounds
  sender : Calendar P.senderCoins
  receiver : Calendar P.receiverCoins
  trial_length : Calendar (trialWidth P)
  trial : Program Trial.n (Trial.input (P := P)) Trial.output
  batch_length : ∀ m, Public m → Calendar (batchWidth P m)
  batch : ∀ m, Public m → Program Batch.n (Batch.input (P := P) (m := m)) Batch.output

def Commitment (P : BitProtocol) : Prop := Nonempty (CommitmentCode P)

theorem commitment (h : CircuitHonest.Honest P) : Commitment P := by
  obtain ⟨U⟩ := Hardware.of_honest h
  exact ⟨⟨U,calendar h.rounds,calendar h.sender,calendar h.receiver,calendar h.bit.1,
    Program.of_bounded h.trialBudget,
    fun k p => calendar (h.strings k ((public_iff k).mp p)).1,
    fun k p => Program.of_bounded (h.stringBudget ((public_iff k).mp p))⟩⟩

namespace CommitmentCode

variable (C : CommitmentCode P)

theorem trial_eq (z : Trial P) :
    (C.calls.checked z).map Prod.fst = C.trial.measure z := by
  rw [C.calls.checked_eq,PMF.pure_map,C.trial.correct_law]

theorem batch_eq (pub : Public m) (z : Batch P m) :
    C.calls.batch z = (C.batch m pub).measure z := by
  rw [C.calls.batch_eq,Program.correct_law]

theorem accepts (ok : PerfectlyCorrect P) (z : Trial P) :
    (C.calls.checked z).map Prod.snd = PMF.pure true := by
  rw [C.calls.checked_eq,PMF.pure_map]
  exact congrArg PMF.pure (z.accepts ok)

end CommitmentCode
end
end OwfCommit.FrontierCircuit.Honest
