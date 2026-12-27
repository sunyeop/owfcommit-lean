import OwfCommit.Circuits.Participants.VerifierCostCall

/-!
# Switch consistency, measurement records and invalid calls

A sweep of the synthesized selector can activate at most one location,
including its orientation. The observer receives the measured bits of
that same call. The retained operator below is extended by an arbitrary
reference, whose dimension is absent from the cost.
-/
namespace OwfCommit.CircuitVerifierCost

open ClassicalInteraction Matrix
open CircuitGates (Location emit project place_active)
open CircuitModel (Network Interface Port)
open CircuitSelector (Source Tables)
open AdaptiveVerifierQuery (Query)
open SharedOpening (decodeReport)
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 2600

variable {B : Network} {T : Tables}

def on (B : Network) (T : Tables) (s d : ℕ) (w : Message)
    (i : Fin (B.gates.limit s)) (a : Location (B.gates.limit s)) : Prop :=
  T.call.switches.run (CircuitSelector.address (key B s d w) i a.1 a.2) = [true]

theorem on_iff (H : T.Implements (Source.network B)) (s d : ℕ) (w : Message)
    (i : Fin (B.gates.limit s)) (a : Location (B.gates.limit s)) :
    on B T s d w i a ↔
      ((Source.network B).load ⟨s,d,w⟩).steps[i.val]? = some (emit a) := by
  let x : Source.Query := ⟨s,d,w⟩
  unfold on key
  rw [(H.load x).enable]
  simp only [List.cons.injEq,and_true]
  exact place_active _ _ i a.1 a.2

theorem at_most_one (H : T.Implements (Source.network B)) (s d : ℕ) (w : Message)
    (i : Fin (B.gates.limit s)) {a b : Location (B.gates.limit s)}
    (ha : on B T s d w i a) (hb : on B T s d w i b) : a = b := by
  have p := (on_iff H _ _ _ _ _).mp ha
  have q := (on_iff H _ _ _ _ _).mp hb
  simpa only [CircuitGates.project_emit] using congrArg project (Option.some.inj (p.symm.trans q))

theorem active_sweeps (H : T.Implements (Source.network B)) (s d : ℕ) (w : Message) :
    (T.call.array (key B s d w) (B.gates.limit s)).word.length ≤ B.gates.limit s := by
  let x : Source.Query := ⟨s,d,w⟩
  change (T.call.array ((Source.network B).key x) ((Source.network B).load x).limit).word.length ≤ _
  rw [(H.load x).array_eq,CircuitSelector.Job.circuit,CircuitGates.place_take]
  exact List.length_take_le _ _

variable (B) (q : Query)

local notation "A" => (B.denote.retime q.round.size)

theorem invalid (bad : B.denote.load q.round.size q.round.d q.encode = none) :
    (A).reply q = InstrumentComposition.sample (PMF.pure none) q.round.d ∧
    (A).challenge q = InstrumentComposition.sample (PMF.pure none) q.round.d ∧
    (A).terminal q = SequentialVerifier.identity q.round.d := by
  have missing : (A).load q.round.n q.round.d q.encode = none := bad
  simp only [Interface.reply,Interface.challenge,Interface.terminal,missing,and_self]

def record (v : Port q.round.d) (i : Fin (2^v.env)) : Message :=
  List.ofFn ((FiniteGateSet.basis v.env).symm i)

theorem measured (v : Port q.round.d)
    (ready : B.denote.load q.round.size q.round.d q.encode = some v)
    (i : Fin (2^v.env)) {r : ℕ} (ρ : JointOperator q.round.d r) :
    let M := (A).measure q v
    (record q v i).length = v.env ∧ v.env ≤ B.gates.limit q.round.size ∧
    M.report i = decodeReport (B.denote.read q.round.size (q.encode ++ record q v i)) ∧
    M.instrument.branch i ρ =
      let K := extendReference q.round.d r
        (MeasuredGateError.kraus q.round.d (2^v.env) v.columns i)
      K * ρ * Kᴴ := by
  have width := selected_env B q.round.size q.round.d q.encode
  rw [Interface.select,ready] at width
  exact ⟨List.length_ofFn,width,rfl,v.measured_branch ((A).measure q v).report ρ i⟩

theorem charge_record (T : Tables) (v : Port q.round.d)
    (ready : B.denote.load q.round.size q.round.d q.encode = some v)
    (i : Fin (2^v.env)) :
    let s := q.round.size
    let d := q.round.d
    let w := q.encode
    packetCost B T s d w + selectorCost B T s d w +
      (2*B.gates.limit s + v.env + (2*(record q v i).length+1) +
        2*((B.denote.read s (w ++ record q v i)).length+1)) ≤ callCost B T s d w := by
  dsimp only [callCost,record]
  rw [Interface.select,ready,List.length_ofFn]
  exact Nat.add_le_add_left
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ (B.denote.bound _ _))) _) _

end
end OwfCommit.CircuitVerifierCost
