import OwfCommit.Circuits.Frontier.HonestTime

/-!
# Charging exactly the calls made on measured graph messages

This execution carries a counter. It looks up both generators' and
both circuits' costs at the actual packet lengths, after appending
the messages that were returned. The uncharged output coincides with
the ordinary measured interaction. The cost bound is pathwise.
-/

namespace OwfCommit.FrontierCircuit.Honest.ArgumentCode

open ArgumentReduction (Relation)
open UniformDirectedCompiler (Compiler)
open CircuitHonest (Trial Translation Repetitions Coins Send Respond Check
  wire play play_answer)
open CircuitHonest.Edges (edge logs)
open GraphAccessBasic (pos edge_pos)
open NativeHonestTree (sampleTuple)
open WordAlgorithmFields (fields)
open SequentialSoundness (logSquaredRounds)
open GraphWire (frame)
open private OwfCommit.FrontierCircuit.Honest.ArgumentCode.sample_eq from OwfCommit.Circuits.Frontier.HonestGraph

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option maxRecDepth 2400

variable {R : Relation} {P : BitProtocol} {D : Compiler R} (U : ArgumentCode P D)
    (z : Translation D)
    (a : Coins P z.n (D.toBinary.toReduction.target z.n z.x).vertices)

def meteredEdge (i : Position z) : ℕ → PMF (Transcript × ℕ)
  | 0 => PMF.pure ([],0)
  | k+1 => (meteredEdge i k).bind fun (t,c) =>
    let x : Send P D := ⟨z.n,z.x,a.rank,i,a.sender (edge i),t⟩
    (U.send.measure x).bind fun w =>
      let y : Query P := .reply z.n (a.receiver (edge i)) t w
      (U.commitment.calls.measure y).map fun b =>
        (t ++ [(w,b)],c + (U.rates.send x.input.length + U.rates.reply y.input.length))

theorem meteredEdge_eq (i : Position z) (k : ℕ) (h : k ≤ P.rounds z.n) :
    U.meteredEdge z a i k = PMF.pure ((one z a i).trace k,
      ∑ j : Fin k, pulseCost z a U.rates i ⟨j.val,j.isLt.trans_le h⟩) := by
  induction k with
  | zero => simp only [meteredEdge,Finset.univ_eq_empty,Finset.sum_empty]; rfl
  | succ k ih =>
    rw [meteredEdge,ih (Nat.le_of_succ_le h),PMF.pure_bind,Fin.sum_univ_castSucc]
    simp only [Program.correct_law,PMF.pure_bind,Hardware.correct_law,PMF.pure_map,
      Trial.trace_next]
    rfl

def meteredRound : PMF ((Message × Bool) × ℕ) :=
  (sampleTuple _ fun i => U.meteredEdge z a i (P.rounds z.n)).bind fun l =>
    let t := fun e => (l (pos e)).1
    let x : Respond P D := ⟨z,a.rank,a.sender,t,a.challenge⟩
    (U.response.measure x).bind fun w =>
      let y : Check D := ⟨z.n,z.x,t,a.challenge,w⟩
      (U.verifier.measure y).map fun b =>
        ((frame (logs t) ++ a.challenge :: w,b.headD false),
          (∑ i, (l i).2) + (U.rates.respond x.input.length + U.rates.verify y.input.length))

theorem meteredRound_eq : U.meteredRound z a = PMF.pure
    ((wire (play z a),(play z a).accepts P z.n (D.toBinary.toReduction.target z.n z.x).graph),
      roundCost z a U.rates) := by
  let l := fun i : Position z => ((play z a).commitments (edge i),∑ j, pulseCost z a U.rates i j)
  have eq : (fun e => (l (pos e)).1) = (play z a).commitments :=
    funext fun e => congrArg (play z a).commitments (edge_pos e)
  have e (i : Position z) : U.meteredEdge z a i (P.rounds z.n) = PMF.pure (l i) :=
    U.meteredEdge_eq z a i _ le_rfl
  rw [meteredRound,OwfCommit.FrontierCircuit.Honest.ArgumentCode.sample_eq _ l e,PMF.pure_bind]
  simp only [eq,Program.correct_law,PMF.pure_bind,PMF.pure_map]
  have answer : (finalMessage z a).output = WireSoundness.encodeAnswer (play z a).response :=
    play_answer z a
  have checked := WireSoundness.check_encodeAnswer P z.n
    (D.toBinary.toReduction.target z.n z.x).graph (play z a).commitments a.challenge
    (play z a).response
  have h : (Check.output P (decision z a)).headD false =
      (play z a).accepts P z.n (D.toBinary.toReduction.target z.n z.x).graph := by
    unfold decision
    rw [answer]
    exact checked
  have out : frame (logs (play z a).commitments) ++ a.challenge :: (finalMessage z a).output =
      wire (play z a) := by rw [answer]; rfl
  exact congrArg (fun y => PMF.pure (y,roundCost z a U.rates)) (Prod.ext out h)

variable (q : Repetitions P D)

def metered : PMF (Message × ℕ) :=
  (sampleTuple (logSquaredRounds q.sample.n)
    (fun i => U.meteredRound q.sample (q.coins i))).map fun t =>
      (fields (fun i => (t i).1.1) ++ [(List.ofFn (fun i => (t i).1.2)).all id],
        ∑ i, (t i).2)

theorem metered_eq : U.metered q = PMF.pure (q.output,U.onlineCost q) := by
  let out := fun i => ((wire (play q.sample (q.coins i)),q.flag i),
    roundCost q.sample (q.coins i) U.rates)
  rw [metered,OwfCommit.FrontierCircuit.Honest.ArgumentCode.sample_eq _ out
    (fun i => U.meteredRound_eq q.sample (q.coins i)),PMF.pure_map]
  exact congrArg (fun v => PMF.pure (v,U.onlineCost q)) q.output_eq

theorem forget_cost : (U.metered q).map Prod.fst = U.repeated q := by
  rw [U.metered_eq,PMF.pure_map,U.repeated_eq]

theorem pathwise : ∃ c k : ℕ, ∀ v : Repetitions P D,
    ∀ y ∈ (U.metered v).support, y.1 = v.output ∧ y.2 ≤ c*(v.size+1)^k := by
  obtain ⟨c,k,h⟩ := U.online_time
  refine ⟨c,k,fun v y hy => ?_⟩
  rw [U.metered_eq,PMF.support_pure,Set.mem_singleton_iff] at hy
  subst y
  exact ⟨rfl,h v⟩

end
end OwfCommit.FrontierCircuit.Honest.ArgumentCode
