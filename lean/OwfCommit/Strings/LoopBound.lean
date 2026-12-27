import OwfCommit.Strings.Model
import OwfCommit.Arguments.Initialization.Capacity

/-! Replay bounds for arbitrary measurement histories. A turn appends one
pair of messages and replaces the private control. Starting a fresh session
adds no new copy of the earlier public transcript to the completed row. -/
namespace OwfCommit.StringCommitment.LoopBound

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits number plus size)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmSlice (joinWords join joinedLen)
open WordAlgorithmTrace (record)
open WordAlgorithmHistory (History concat singleton)
open ProverInitializationScript (Script)
open ProverInitializationTape (Tape)
open ProverInitializationRepeat (Clocked Info)
open ProverInitializationCoins (fair)
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2400

variable {P : BitProtocol} {m : ℕ → ℕ} {A : Sender m}

def rise (cap reply : ℕ) := 2 * (2*cap + 2*reply + 3) + cap

theorem rise_poly {X : Type} {r cap reply : X → ℕ}
    (K : Poly r cap) (B : Poly r reply) : Poly r (fun i => rise (cap i) (reply i)) :=
  ((const r 2).mul ((((const r 2).mul K).add ((const r 2).mul B)).add (const r 3))).add K

theorem replay {d k : ℕ} (stride : ℕ) (f : ℕ → Row → Script d k Row)
    (x : Row) (h : ProverInitializationScript.History k) (j b : ℕ)
    (step : ∀ i y t, (save ((f i y).value t)).length ≤ (save y).length + b) :
    (save (Script.replay stride f x h j)).length ≤ (save x).length + j * b := by
  induction j with
  | zero => simp [Script.replay]
  | succ j ih =>
    rw [Script.replay,Nat.succ_mul,← Nat.add_assoc]
    exact (step ..).trans (Nat.add_le_add_right ih _)

theorem append (s : Transcript) (c : Message) (x : Row) :
    (save (s ++ x.1,x.2)).length + (save ([],c)).length =
      (save (s,c)).length + (save x).length := by
  simp only [save,joinedLen,record,WordAlgorithmPair.pack_len,List.length_append,
    List.length_nil,WordAlgorithmTrace.body_append,WordAlgorithmTrace.body_nil]
  omega

variable {n b : ℕ} (a : Uniform A)
    (B : ∀ r t z, (P.reply n r t z).length ≤ b)

theorem add_bound (r : Bits (P.receiverCoins n)) (x : Row) (z : Message × Message)
    (Z : z.1.length ≤ A.cap n ∧ z.2.length ≤ A.cap n)
    (L : (P.reply n r x.1 z.1).length ≤ b) :
    (save (add P n r x.1 z)).length ≤ (save x).length + rise (A.cap n) b := by
  simp only [save,add,joinedLen,ProverInitializationCapacity.append,rise]
  omega

include a B

theorem turn_bound (s : Transcript) (r : Bits (P.receiverCoins n)) (j : ℕ)
    (x : Row) (t : ProverInitializationScript.History (space P A n)) :
    (save ((turn P A n s r j x).value t)).length ≤ (save x).length + rise (A.cap n) b := by
  exact add_bound (A := A) (P := P) r x ((issue P A n (s ++ x.1) x.2).value t)
    (a.length n (s ++ x.1) x.2 (ProverInitializationScript.readout _ t)) (B ..)

theorem rounds_bound (s : Transcript) (r : Bits (P.receiverCoins n))
    (x : Row) (j : ℕ) (t : ProverInitializationScript.History (space P A n)) :
    (save ((rounds P A n s r x j).value t)).length ≤ (save x).length + j * rise (A.cap n) b :=
  replay 1 (turn P A n s r) x t j _ (turn_bound a B s r)

theorem session_bound (j : ℕ) (x : Row) (t : ProverInitializationScript.History (space P A n)) :
    (save ((session P A n j x).value t)).length ≤
      (save x).length + P.rounds n * rise (A.cap n) b := by
  let r := (fair (A.width n) (space P A n) (P.receiverCoins n)).value (t.take 1)
  let y := (rounds P A n x.1 r ([],x.2) (P.rounds n)).value (t.drop 1)
  have L : (save y).length ≤ (save ([],x.2)).length + P.rounds n * rise (A.cap n) b :=
    rounds_bound a B x.1 r _ _ _
  have E := append x.1 x.2 y
  change (save (x.1 ++ y.1,y.2)).length ≤ _
  change (save (x.1 ++ y.1,y.2)).length + (save ([],x.2)).length =
    (save x).length + (save y).length at E
  omega

end
end OwfCommit.StringCommitment.LoopBound
