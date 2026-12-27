import OwfCommit.Circuits.Frontier.HonestBase

/-!
# Online TM0 machines and the aggregate resource bound

Use four finite tables, one for each kind of invocation. Each reads the
same packet as its NAND circuit. For arbitrary queries the time is bounded
by packet length. Along honest executions a stronger polynomial in the
security parameter bounds the sum, including the opening and verification.
-/

namespace OwfCommit.FrontierCircuit.Honest

open CircuitBoolean (Family key)
open CircuitHonest (Calls evaluate Trial Batch)
open HonestImplementationWire (encode)
open WordAlgorithmGrowth (Poly const)
open UniformTuringMachine (Runs)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000

variable {P : BitProtocol} {m : ℕ → ℕ}

inductive Role where
  | send | reply | opening | verify

def select (A : Calls) : Role → Family
  | .send => A.send
  | .reply => A.reply
  | .opening => A.opening
  | .verify => A.verify

/-- The two parties receive only the arguments of their API calls. -/
inductive Query (P : BitProtocol) where
  | send (n : ℕ) (bit : Bool) (coins : Bits (P.senderCoins n)) (history : Transcript)
  | reply (n : ℕ) (coins : Bits (P.receiverCoins n)) (history : Transcript) (word : Message)
  | opening (n : ℕ) (bit : Bool) (coins : Bits (P.senderCoins n)) (history : Transcript)
  | verify (n : ℕ) (history : Transcript) (bit : Bool) (word : Message)

namespace Query

def role : Query P → Role
  | .send .. => .send
  | .reply .. => .reply
  | .opening .. => .opening
  | .verify .. => .verify

def input : Query P → Message
  | .send n bit coins t => encode n t bit (List.ofFn coins) []
  | .reply n coins t w => encode n t false (List.ofFn coins) w
  | .opening n bit coins t => encode n t bit (List.ofFn coins) []
  | .verify n t bit w => encode n t bit [] w

def output : Query P → Message
  | .send n bit coins t => P.send n bit coins t
  | .reply n coins t w => P.reply n coins t w
  | .opening n bit coins t => P.openBit n bit coins t
  | .verify n t bit w => [P.verify n t bit w]

theorem correct {A : Calls} (h : A.Valid P) (q : Query P) :
    evaluate (select A q.role) q.input = q.output := by
  cases q with
  | send n b s t => exact h.send n b s t
  | reply n r t w => exact h.reply n r t w
  | opening n b s t => exact h.opening n b s t
  | verify n t b w => exact h.verify n t b w

end Query

/-- One pair of calls for each actual prefix, then the final opening. -/
def history (z : Trial P) : List (Query P) :=
  (List.ofFn fun j : Fin (P.rounds z.n) =>
    let t := z.history.take j.val
    let w := P.send z.n z.bit z.sender t
    [Query.send z.n z.bit z.sender t,.reply z.n z.receiver t w]).flatten ++
    [.opening z.n z.bit z.sender z.history,.verify z.n z.history z.bit z.opening]

abbrev Work := Role → ℕ → ℕ

def amount (p : Work) (q : Query P) := p q.role q.input.length

def total (p : Work) (z : Trial P) := ((history z).map (amount p)).sum

def strings (p : Work) (z : Batch P m) := ∑ i, total p (z.atIndex i)

def prices (A : Calls) : Work := fun r => (select A r).wireCount

theorem total_nand (A : Calls) (z : Trial P) : total (prices A) z = A.cost z := by
  simp only [total,history,List.map_append,List.sum_append,List.map_flatten,List.sum_flatten,
    List.map_ofFn,List.sum_ofFn,Function.comp_apply,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Nat.add_zero]
  rfl

theorem packet_le (A : Family) (n : ℕ) : n + 1 ≤ A.wireCount n := by
  let i : Fin (A.capacity n + 1) := 0
  have le : n < (A.net (key n i.val)).width := A.inputs _ _
  have bound : n+1 ≤ A.last (key n i.val) := (show n+1 ≤ _ from le).trans (A.net _).bound
  exact bound.trans ((Nat.le_succ _).trans
      (Finset.single_le_sum (f := fun j : Fin (A.capacity n+1) => A.last (key n j.val)+1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))

def Bounded (P : BitProtocol) (p : Work) : Prop :=
  ∃ b : ℕ → ℕ, Poly id b ∧ (∀ z : Trial P, total p z ≤ b z.n) ∧
    ∀ m (z : Batch P m), strings p z ≤ m z.n * b z.n

private theorem cap {p : ℕ → ℕ} (h : Poly id p) :
    ∃ b, Poly id b ∧ ∀ n k : ℕ, k ≤ n → p k ≤ b n := by
  obtain ⟨c,k,H⟩ := h
  exact ⟨fun n => c*(n+1)^k,⟨c,k,fun _ => le_rfl⟩,fun n l le =>
    (H l).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ le) k))⟩

private theorem majorant (p : Work) (h : ∀ r, Poly id (p r)) :
    ∃ b, Poly id b ∧ ∀ n k : ℕ, k ≤ n → ∀ r, p r k ≤ b n := by
  obtain ⟨s,S,hs⟩ := cap (h .send)
  obtain ⟨a,A,ha⟩ := cap (h .reply)
  obtain ⟨o,O,ho⟩ := cap (h .opening)
  obtain ⟨v,V,hv⟩ := cap (h .verify)
  refine ⟨_,(S.add A).add (O.add V),fun n k le r => ?_⟩
  have u := hs n k le
  have w := ha n k le
  have x := ho n k le
  have y := hv n k le
  cases r <;> omega

private theorem on_list (A : Calls) (p : Work) {b c : ℕ}
    (cap : ∀ k, k ≤ b → ∀ r, p r k ≤ c)
    (qs : List (Query P)) (h : (qs.map (amount (prices A))).sum ≤ b) :
    (qs.map (amount p)).sum ≤ (qs.map (amount (prices A))).sum * c := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.map_cons,List.sum_cons] at h
    have w : q.input.length + 1 ≤ amount (prices A) q := packet_le _ _
    have entry : amount p q ≤ amount (prices A) q * c := by
      apply (cap q.input.length (by omega) q.role).trans
      exact Nat.le_mul_of_pos_left c (by omega)
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.add_mul]
    exact Nat.add_le_add entry (ih (by omega))

/-- Replacing each online operation by any polynomial cost in its
packet length preserves an aggregate polynomial bound. This uses the
actual input wires of the four honest NAND families. -/
theorem bounded_of_calls {A : Calls} (a : A.Bounded P)
    (p : Work) (h : ∀ r, Poly id (p r)) : Bounded P p := by
  obtain ⟨b,hb,H,_⟩ := a
  obtain ⟨c,hc,K⟩ := majorant p h
  have single (z : Trial P) : total p z ≤ b z.n * c (b z.n) := by
    have e : total (prices A) z ≤ b z.n := (total_nand A z).trans_le (H z)
    exact (on_list A p (K (b z.n)) (history z) e).trans (Nat.mul_le_mul_right _ e)
  refine ⟨_,hb.mul (hc.compose (a := b) hb),single,fun m z => ?_⟩
  calc
    _ ≤ ∑ _ : Fin (m z.n), b z.n * c (b z.n) :=
      Finset.sum_le_sum fun i _ => single (z.atIndex i)
    _ = _ := by simp

/-- The four tables are independent of the security parameter, histories
and random tapes. No receiver data are used by the send and opening calls. -/
structure Online (P : BitProtocol) where
  nand : Calls
  valid : nand.Valid P
  bound : nand.Bounded P
  machine : ∀ r, Engine (select nand r)

namespace Online

variable (U : Online P)

def prices : Work := fun r => (U.machine r).clock

theorem time : Bounded P U.prices :=
  bounded_of_calls U.bound U.prices (fun r => (U.machine r).clock_poly)

theorem runs (q : Query P) :
    let M := U.machine q.role
    @Runs M.states M.start M.table q.input q.output (M.clock q.input.length) :=
  (U.machine q.role).runs (q.correct U.valid)

theorem of_honest (h : CircuitHonest.Honest P) : Nonempty (Online P) := by
  obtain ⟨A,a,b⟩ := h.calls
  exact ⟨⟨A,a,b,fun r => Classical.choice (Engine.exists_for _)⟩⟩

end Online
end
end OwfCommit.FrontierCircuit.Honest
