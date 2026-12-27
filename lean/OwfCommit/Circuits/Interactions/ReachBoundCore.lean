import OwfCommit.Circuits.Interactions.Reach
import OwfCommit.Protocol.HonestImplementation.Timing

/-!
# A uniform request bound for a verifier network

Bound the actual query encoding, including the binary transcript counts,
the first stopped message and the response sent after the challenge.
The opening machine runs on each recorded transcript. Its correctness
holds on arbitrary transcripts, including histories with invalid replies.
The cycle and full-response estimates allow any set of disclosed edges.
-/
namespace OwfCommit.CircuitModel.NandVerifier

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol MatrixGuess
open AdaptiveVerifierProgram (History request)
open AdaptiveVerifierQuery (Phase)
open AdaptiveVerifierTree (cycleMessage fullMessage)
open HonestImplementationTiming (Protocol)
open RoundScheduleTraffic (Small Table Guard)
open VerifierQuerySize (traceLimit traceBound stopBound)
open VerifierQueryWire (history phase)
open NPRowCodec (encodeNat encodeTranscript)
open WordAlgorithmGrowth

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 2400

namespace Reach

private theorem sum_bound {n c : ℕ} {f : Fin n → ℕ} (h : ∀ i, f i ≤ c) :
    ∑ i, f i ≤ n*c := by
  calc
    _ ≤ ∑ _ : Fin n, c := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

private theorem nat_length (i : ℕ) : (encodeNat i).length ≤ 2*i+3 := by
  have log : Nat.clog 2 (i+1) ≤ i+1 :=
    (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (Nat.lt_pow_self Nat.one_lt_two).le
  rw [NPRowCodec.encodeNat_length]
  omega

variable {U V L h : ℕ} {P : BitProtocol}

/-- The on-wire transcript uses a binary count, whereas the local
record used by the opening routine has a unary count. -/
theorem transcript_length {t : Transcript} (s : Small U V L t) :
    (encodeTranscript t).length ≤ 2*traceLimit U V L+1 := by
  have bound := traceBound t s.length s.widths
  rw [WordAlgorithmGather.size_record] at bound
  rw [encodeTranscript,List.length_append,← VerifierQueryBinary.exchanges]
  have count := nat_length t.length
  omega

theorem history_length {H : History h} (s : Table U V L H) :
    (history H.commitments).length ≤ entries h*(2*traceLimit U V L+1) := by
  change (GraphWire.encodeVector encodeTranscript
    (fun i : Fin (entries h) => H.commitments ((edgeOrder h).get i))).length ≤ _
  rw [GraphWire.encodeVector_length]
  exact sum_bound fun i => transcript_length (s.small _)

/-- All data following the phase, including a possibly nonempty
stopped field. -/
def common (J : Round) (u t : ℕ) :=
  (2*(RoundInput.input J).length+1) +
    (entries J.h*(2*t+1) + (2*entries J.h+2*u+3))

theorem request_length {J : Round} {H : History J.h} (s : Table U V L H)
    {p : Phase} {a : ℕ} (bound : (phase p).length ≤ a) :
    (request J H p).encode.length ≤ a + common J U (traceLimit U V L) := by
  change (phase p ++ (GraphWire.frame (RoundInput.input J) ++
    (history H.commitments ++ VerifierQueryHistory.stopped H.stopped))).length ≤ _
  rw [List.length_append,List.length_append,List.length_append,GraphWire.frame_length]
  exact Nat.add_le_add bound (Nat.add_le_add le_rfl
    (Nat.add_le_add (history_length s) (stopBound H s.failure)))

def openingLimit (E : Protocol P) (n t : ℕ) :=
  E.code.opening.fuel (n + 2*t + 2*P.senderCoins n + 4)

/-- Use the length of the supplied transcript in the opening clock.
This does not require the transcript to be honest or accepted. -/
theorem opening_length (E : Protocol P) (n : ℕ) {t : Transcript} (s : Small U V L t)
    (b : Bool) (z : Bits (P.senderCoins n)) :
    (P.openBit n b z t).length ≤ openingLimit E n (traceLimit U V L) := by
  have enc : (HonestImplementationWire.encode n t b (List.ofFn z) []).length ≤
      n + 2*traceLimit U V L + 2*P.senderCoins n + 4 := by
    rw [HonestImplementationWire.encode_len,List.length_ofFn,List.length_nil]
    have bound := traceBound t s.length s.widths
    omega
  exact (HonestImplementationRuntime.metered (E.code.opening_ok n b z t) enc).2

def answerLimit (E : Protocol P) (J : Round) (t : ℕ) :=
  1 + J.h^2 + entries J.h*(2*openingLimit E J.n t + 2)

theorem cycle_length (E : Protocol P) {J : Round} {H : History J.h} (s : Table U V L H)
    (C : Cycle J.h) (z : CycleTapes P J.n C) :
    (cycleMessage P J C z H).length ≤ answerLimit E J (traceLimit U V L) := by
  rw [cycleMessage,GraphWire.cycleWire_length,answerLimit]
  apply Nat.add_le_add (Nat.le_add_right ..)
  apply sum_bound
  intro i
  split
  · apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    exact opening_length E J.n (s.small _) _ _
  · omega

theorem full_length (E : Protocol P) {J : Round} {H : History J.h} (s : Table U V L H)
    (π : Relabeling J.h) (C : Cycle J.h) (z : CycleTapes P J.n C) :
    (fullMessage P J π C z H).length ≤ answerLimit E J (traceLimit U V L) := by
  simp only [fullMessage,GraphWire.fullWire_length,answerLimit]
  apply Nat.add_le_add le_rfl
  apply sum_bound
  intro i
  apply Nat.add_le_add _ (by decide : 1 ≤ 2)
  apply Nat.mul_le_mul_left
  exact opening_length E J.n (s.small _) _ _

/-- One allowance covers the two-bit tag and both types of payload. -/
def phaseLimit (J : Round) (u t a : ℕ) :=
  2 + ((2*entries J.h+3) + (2*t+1) + (2*u+1)) + (2*a+1)

theorem reply_length {J : Round} (i : Fin (entries J.h)) {t : Transcript}
    (s : Small U V L t) {m : Message} (sent : m.length ≤ U) (a : ℕ) :
    (phase (.reply i.val t m)).length ≤ phaseLimit J U (traceLimit U V L) a := by
  change (false :: false :: (encodeNat i.val ++ encodeTranscript t ++
    GraphWire.frame m)).length ≤ _
  simp only [List.length_cons,List.length_append,GraphWire.frame_length,phaseLimit]
  have edge := nat_length i.val
  have inside := i.isLt
  have tr := transcript_length s
  omega

theorem delivery_length {w : Message} {a : ℕ} (ha : w.length ≤ a) (J : Round) (u t : ℕ) :
    (phase (.deliver w)).length ≤ phaseLimit J u t a := by
  change (true :: false :: GraphWire.frame w).length ≤ _
  rw [List.length_cons,List.length_cons,GraphWire.frame_length,phaseLimit]
  omega

def alphabet (B : Network) (J : Round) := (B.denote.retime J.size).cap J.n

def budget (E : Protocol P) (B : Network) (u : ℕ → ℕ) (J : Round) :=
  let t := traceLimit (u J.n) (alphabet B J) (P.rounds J.n)
  phaseLimit J (u J.n) t (answerLimit E J t) + common J (u J.n) t

theorem alphabet_poly (B : Network) : Poly Round.size (alphabet B) := by
  apply (((Network.limit_poly B.reader).restrict Round.size).add (const _ 1)).mono
  intro J
  change (B.reader.limit J.size - 1 + 1)*(J.n+1)^0 ≤ B.reader.limit J.size + 1
  rw [pow_zero,Nat.mul_one]
  omega

theorem polynomial (E : Protocol P) (B : Network) {u : ℕ → ℕ} (p : Poly id u) :
    Poly Round.size (budget E B u) := by
  have F := RoundInputCodeInput.roomFor
  have n := WordAlgorithmJoin.size F RoundInputCodeInput.parameter
  have v := WordAlgorithmJoin.size F RoundInputCodeInput.vertices
  have e := WordAlgorithmJoin.size F (VerifierQueryBinary.count F RoundInputCodeInput.vertices)
  have sender := (E.scale.sender.restrict Round.n).raise n
  have rounds := (E.scale.rounds.restrict Round.n).raise n
  have U := (p.restrict Round.n).raise n
  have T := VerifierQuerySize.tracePoly U (alphabet_poly B) rounds
  have one := const Round.size 1
  have two := const Round.size 2
  have three := const Round.size 3
  have O := (((n.add (two.mul T)).add (two.mul sender)).add (const _ 4)).fuel E.code.opening
  have A := (one.add (v.pow 2)).add (e.mul ((two.mul O).add two))
  have reply := (((two.mul e).add three).add ((two.mul T).add one)).add ((two.mul U).add one)
  have ph := (two.add reply).add ((two.mul A).add one)
  have stopped := ((two.mul e).add (two.mul U)).add three
  have hist := (e.mul ((two.mul T).add one)).add stopped
  exact ph.add (((two.mul F).add one).add hist)

end Reach

open Reach (alphabet answerLimit phaseLimit)

/-- A single clock covers every history satisfying the traffic bounds.
The verifier's alphabet bound depends only on the network, so choosing
the request clock here introduces no circular dependence. -/
theorem cover_of_protocol {P : BitProtocol} (E : Protocol P) (B : Network)
    {u : ℕ → ℕ} (p : Poly id u) (guard : ∀ n, Guard P n (u n)) :
    ∃ c k, Covers ⟨B,c,k⟩ P u := by
  obtain ⟨c,k,bound⟩ := Reach.polynomial E B p
  let t := fun J : Round => traceLimit (u J.n) (alphabet B J) (P.rounds J.n)
  let a := fun J => phaseLimit J (u J.n) (t J) (answerLimit E J (t J))
  have fit (J : Round) (H : History J.h)
      (s : Table (u J.n) (alphabet B J) (P.rounds J.n) H)
      (q : Phase) (hq : (phase q).length ≤ a J) :
      (request J H q).encode.length ≤ c*(J.size+1)^k :=
    (Reach.request_length (J := J) s hq).trans (bound J)
  have tags (J) : 2 ≤ a J := by unfold a phaseLimit; omega
  refine ⟨c,k,guard,?_,?_,?_,?_,?_⟩
  · intro J H s e current prefixFit b z
    exact fit J H s _ (Reach.reply_length (J := J) e prefixFit
      (guard J.n b z current prefixFit.length) _)
  · intro J H s
    exact fit J H s .challenge (tags J)
  · intro J H s
    exact fit J H s .abort (tags J)
  · intro J H s C tapes
    exact fit J H s _ (Reach.delivery_length (Reach.cycle_length E (J := J) s C tapes) _ _ _)
  · intro J H s π C tapes
    exact fit J H s _ (Reach.delivery_length (Reach.full_length E (J := J) s π C tapes) _ _ _)

end
end OwfCommit.CircuitModel.NandVerifier
