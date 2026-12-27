import OwfCommit.Circuits.Honest.HonestStrings
import OwfCommit.Circuits.GateLists.Boolean

/-!
# P-uniform NAND circuits for both honest parties

The same four families compute the two parties' online calls at every
security parameter. The total wire count on the honest prefixes has a
polynomial upper bound. Separate batch circuits produce the full honest
record on any fixed choice of the two tapes.
-/

namespace OwfCommit.CircuitHonest

open CircuitBoolean (Family)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits)
open WordAlgorithmFlush (fits_of_computes)
open UniformWordMachine (Machine)
open HonestImplementationWire (encode Implementation)
open HonestImplementationTiming (Efficient Protocol)
open StringCommitment (Generated)
open LengthNormalization (Secure)
open ProtocolConstructionEndpoint (protocol)

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {u v : X → Message} {P : BitProtocol} {m : ℕ → ℕ}

/-- Decode the final one-delimited output, including any trailing data zeros. -/
def evaluate (A : Family) (w : Message) := CircuitNP.decode (A.run w)

def Realizes (u v : X → Message) : Prop :=
  ∃ A : Family, ∀ x, evaluate A (u x) = v x

theorem evaluate_computable (A : Family) : Computes List.length id (evaluate A) :=
  MachineNP.Prepare.decode (self _) A.computes

theorem realize_machine (M : Machine) : ∃ A : Family, ∀ w, evaluate A w = run M w := by
  obtain ⟨A,bound,H⟩ := CircuitBoolean.of_computes (run_computable M)
  refine ⟨A,fun w => ?_⟩
  rw [evaluate,H]
  have h := CircuitNP.decode_seed (v := A.capacity w.length) (k := A.capacity w.length+1)
    (run M w) (Nat.lt_succ_of_le (bound w)) le_rfl
  rwa [List.take_of_length_le (by rw [List.length_ofFn])] at h

theorem realizes_iff :
    Realizes u v ↔ Computes (fun x => (u x).length) u v := by
  constructor
  · rintro ⟨A,h⟩
    exact ((evaluate_computable A).restrict u).output h
  · intro h
    obtain ⟨M,H⟩ := WordAlgorithmRelease.machine h (fits_of_computes h (self _))
    obtain ⟨A,a⟩ := realize_machine M
    exact ⟨A,fun x => (a _).trans (run_eq M (H x) le_rfl)⟩

/-- An input format of polynomial length induces a polynomial bound on the
total number of wires. It includes all the output bits and padding. -/
theorem Realizes.budget {r : X → ℕ} (a : Realizes u v) (input : Fits r u) :
    ∃ A : Family, (∀ x, evaluate A (u x) = v x) ∧
      Poly r (fun x => A.wireCount (u x).length) := by
  obtain ⟨A,h⟩ := a
  exact ⟨A,h,A.polynomial.compose (a := fun x => (u x).length) input⟩

/-- P-uniform circuits receive the unary security parameter and output
one bit per unit of public length. -/
def Width (a : ℕ → ℕ) := Realizes GateStream.unary (digits a)

theorem width_iff (a : ℕ → ℕ) : Width a ↔ Generated a := by
  rw [Width,realizes_iff]
  constructor
  · intro h
    exact h.raise (ArgumentImplementationJobs.unary_room id)
  · intro h
    exact h.raise ((self _).mono fun n => by simp [GateStream.unary])

/-- The four online circuits see only their own encoded query. In particular,
the sender circuit receives no receiver coins. -/
structure Calls where
  send : Family
  reply : Family
  opening : Family
  verify : Family

namespace Calls

variable (A : Calls)

structure Valid (P : BitProtocol) : Prop where
  send : ∀ n b s t, evaluate A.send (encode n t b (List.ofFn s) []) = P.send n b s t
  reply : ∀ n r t w, evaluate A.reply (encode n t false (List.ofFn r) w) = P.reply n r t w
  opening : ∀ n b s t, evaluate A.opening (encode n t b (List.ofFn s) []) = P.openBit n b s t
  verify : ∀ n t b w, evaluate A.verify (encode n t b [] w) = [P.verify n t b w]

theorem of_implementation (E : Implementation P) : ∃ A : Calls, A.Valid P := by
  obtain ⟨s,hs⟩ := realize_machine E.send
  obtain ⟨r,hr⟩ := realize_machine E.reply
  obtain ⟨o,ho⟩ := realize_machine E.opening
  obtain ⟨v,hv⟩ := realize_machine E.verify
  exact ⟨⟨s,r,o,v⟩,
    fun n b c t => (hs _).trans (run_eq _ (E.send_ok n b c t) le_rfl),
    fun n c t w => (hr _).trans (run_eq _ (E.reply_ok n c t w) le_rfl),
    fun n b c t => (ho _).trans (run_eq _ (E.opening_ok n b c t) le_rfl),
    fun n t b w => (hv _).trans (run_eq _ (E.verify_ok n t b w) le_rfl)⟩

private theorem machine (C : Family) :
    ∃ M : Machine, ∀ w : Message, StackProgramCompose.Outputs M w.length w (evaluate C w) :=
  WordAlgorithmRelease.machine (evaluate_computable C)
    (fits_of_computes (evaluate_computable C) (self _))

theorem equivalent : (∃ C : Calls, C.Valid P) ↔ Nonempty (Implementation P) := by
  constructor
  · rintro ⟨C,h⟩
    obtain ⟨s,hs⟩ := machine C.send
    obtain ⟨r,hr⟩ := machine C.reply
    obtain ⟨o,ho⟩ := machine C.opening
    obtain ⟨v,hv⟩ := machine C.verify
    refine ⟨⟨s,r,o,v,?_,?_,?_,?_⟩⟩
    · intro n b c t
      rw [← h.send]
      exact hs _
    · intro n c t w
      rw [← h.reply]
      exact hr _
    · intro n b c t
      rw [← h.opening]
      exact ho _
    · intro n t b w
      rw [← h.verify]
      exact hv _
  · rintro ⟨E⟩
    exact of_implementation E

def roundCost (z : Trial P) (j : Fin (P.rounds z.n)) :=
  let t := z.history.take j.val
  let w := P.send z.n z.bit z.sender t
  A.send.wireCount (encode z.n t z.bit (List.ofFn z.sender) []).length +
    A.reply.wireCount (encode z.n t false (List.ofFn z.receiver) w).length

def terminalCost (z : Trial P) :=
  A.opening.wireCount (encode z.n z.history z.bit (List.ofFn z.sender) []).length +
    A.verify.wireCount (encode z.n z.history z.bit [] z.opening).length

def cost (z : Trial P) := (∑ j, A.roundCost z j) + A.terminalCost z

def batchCost (z : Batch P m) := ∑ i, A.cost (z.atIndex i)

def Bounded (P : BitProtocol) :=
  ∃ b : ℕ → ℕ, Poly id b ∧
    (∀ z : Trial P, A.cost z ≤ b z.n) ∧
    ∀ m (z : Batch P m), A.batchCost z ≤ m z.n * b z.n

private theorem majorant (C : Family) {f : ℕ → ℕ} (h : Poly id f) :
    ∃ b : ℕ → ℕ, Poly id b ∧ ∀ n l, l ≤ f n → C.wireCount l ≤ b n := by
  obtain ⟨c,k,p⟩ := C.polynomial
  exact ⟨_,(const id c).mul ((h.add (const id 1)).pow k),fun _ l hl =>
    (p l).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ hl) k))⟩

private theorem packet_size {M : Machine} {n k : ℕ} {t : Transcript}
    {b : Bool} {s a v : Message}
    (called : HonestImplementationRuntime.Called M n t b s a v k) :
    (encode n t b s a).length ≤ k := by
  obtain ⟨_,_,_,le⟩ := called
  omega

theorem bounded (E : Protocol P) : A.Bounded P := by
  let K := E.costs (fun _ => 0) (const id 0)
  have H : HonestImplementationTiming.Charged E K := HonestImplementationTiming.charged E _ (const id 0)
  have F : Poly id (fun n => K.send n + K.reply n + K.opening n + K.verify n) :=
    K.callsPolynomial
  obtain ⟨s,ps,hs⟩ := majorant A.send F
  obtain ⟨r,pr,hr⟩ := majorant A.reply F
  obtain ⟨o,po,ho⟩ := majorant A.opening F
  obtain ⟨v,pv,hv⟩ := majorant A.verify F
  let b := fun n => P.rounds n * (s n + r n) + (o n + v n)
  have single (z : Trial P) : A.cost z ≤ b z.n := by
    have h := HonestImplementationTiming.honest E H z.n z.bit z.sender z.receiver
    apply Nat.add_le_add
    · calc
        _ ≤ ∑ _ : Fin (P.rounds z.n), (s z.n + r z.n) := by
          apply Finset.sum_le_sum
          intro j _
          obtain ⟨x,y⟩ := h.1 j.val
          exact Nat.add_le_add (hs z.n _ ((packet_size x).trans (by omega)))
            (hr z.n _ ((packet_size y).trans (by omega)))
        _ = _ := by simp
    · exact Nat.add_le_add (ho z.n _ ((packet_size h.2.1).trans (by omega)))
        (hv z.n _ ((packet_size h.2.2).trans (by omega)))
  refine ⟨b,(E.scale.rounds.mul (ps.add pr)).add (po.add pv),single,?_⟩
  intro m z
  calc
    _ ≤ ∑ _ : Fin (m z.n), b z.n := Finset.sum_le_sum fun i _ => single (z.atIndex i)
    _ = _ := by simp

end Calls

theorem efficient_iff :
    Efficient P ↔ (∃ A : Calls, A.Valid P) ∧ Nonempty (HonestImplementationScale.Scale P) := by
  rw [Calls.equivalent]
  constructor
  · rintro ⟨E⟩
    exact ⟨⟨E.code⟩,⟨E.scale⟩⟩
  · rintro ⟨⟨I⟩,⟨S⟩⟩
    exact ⟨⟨I,S⟩⟩

structure Honest (P : BitProtocol) : Prop where
  calls : ∃ A : Calls, A.Valid P ∧ A.Bounded P
  rounds : Width P.rounds
  sender : Width P.senderCoins
  receiver : Width P.receiverCoins
  bit : Width (trialWidth P) ∧ Realizes (Trial.input (P := P)) Trial.output
  strings : ∀ m, Width m →
    Width (batchWidth P m) ∧ Realizes (Batch.input (P := P) (m := m)) Batch.output

theorem of_efficient (fast : Efficient P) (S : Schedule P) : Honest P := by
  obtain ⟨E⟩ := fast
  obtain ⟨A,h⟩ := Calls.of_implementation E.code
  refine ⟨⟨A,h,A.bounded E⟩,(width_iff _).2 S.rounds,(width_iff _).2 S.sender,
    (width_iff _).2 S.receiver,⟨(width_iff _).2 S.trial,?_⟩,?_⟩
  · exact realizes_iff.mpr (trial E S.rounds (self _) id (identity _ _)).1
  · intro m M
    have gen := (width_iff m).mp M
    exact ⟨(width_iff _).2 (S.batch gen),realizes_iff.mpr (batch E S.rounds gen)⟩

theorem honest {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f) :
    Honest (protocol hf) :=
  of_efficient (ProtocolConstructionEndpoint.honest_efficiency_correctness_hiding hf).1 (schedule hf)

end OwfCommit.CircuitHonest
