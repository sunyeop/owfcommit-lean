import OwfCommit.Circuits.Ancillas.Participant
import OwfCommit.Circuits.Ancillas.ParticipantCostTime
import OwfCommit.Circuits.Adaptive.SenderCost
import OwfCommit.Circuits.Adaptive.SenderLaw

/-!
# Worst-case bounds for fresh-work participants

The gate printer and observer are charged their elapsed TM0 transitions
on bounded input prefixes. Only the intermediate records enable instructions.
We charge separately for the measured temporary register. The commitment
port uses a padded binary address and the graph port can read all raw bits.
A single polynomial allowance covers both conventions.
-/
namespace OwfCommit.CircuitFreshParticipant.Family

open AdaptiveSender (Input input limit fits address address_eq)
open AdaptiveSender.Family (address_size)
open AdaptiveVerifier (Control ceiling ceiling_poly dominates branch branch_le)
open UniformTuringMachine (Runs)
open CircuitDefer (blank)
open CircuitFeedforward (encode)
open FreshAncilla (bits)
open NPRowCodec (encodeNat)
open WordAlgorithmGrowth (Poly const)
open SenderMachine (Query)
open Timing (Finished elapsed elapsed_iff elapsed_poly elapsed_runs)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 730000
set_option maxRecDepth 2500

variable (A : Family)

abbrev Log (n : ℕ) (w : Message) := Bits (A.measured n w)

def printer : Control Input.n input (fun x : A.Domain => encode (A.program x.n x.w)) :=
  Classical.choice (Control.exists_of A.writer)

def observer : Control Input.n input (fun x : A.Domain => A.out x.n x.w) :=
  Classical.choice (Control.exists_of A.reader)

theorem prints (n : ℕ) (w : Message) :
    @Runs A.printer.State A.printer.start A.printer.table (input (A.atInput n w))
      (encode (A.operations n w)) (A.printer.clock n) :=
  A.printer.runs (A.atInput n w)

theorem observes (n : ℕ) (w : Message) :
    @Runs A.observer.State A.observer.start A.observer.table (input (A.atInput n w))
      (A.answer n w) (A.observer.clock n) :=
  A.observer.runs (A.atInput n w)

def printTime (n : ℕ) (w : Message) := elapsed A.printer (A.atInput n w)

def readTime (n : ℕ) (w : Message) := elapsed A.observer (A.atInput n w)

theorem printTime_iff (n : ℕ) (w : Message) (k : ℕ) :
    Finished A.printer (A.atInput n w) k ↔ k = A.printTime n w :=
  elapsed_iff _ _ _

theorem readTime_iff (n : ℕ) (w : Message) (k : ℕ) :
    Finished A.observer (A.atInput n w) k ↔ k = A.readTime n w :=
  elapsed_iff _ _ _

theorem prints_exact (n : ℕ) (w : Message) :
    @Runs A.printer.State A.printer.start A.printer.table (input (A.atInput n w))
      (encode (A.operations n w)) (A.printTime n w) :=
  elapsed_runs A.printer (A.atInput n w)

theorem observes_exact (n : ℕ) (w : Message) :
    @Runs A.observer.State A.observer.start A.observer.table (input (A.atInput n w))
      (A.answer n w) (A.readTime n w) :=
  elapsed_runs A.observer (A.atInput n w)

/-- An appended observation fills at most the unused part of the input
port. In particular, a long query does not force a scan to its end. -/
theorem window (n : ℕ) (w u : Message) :
    (A.atInput n (w ++ u)).w = (A.atInput n w).w ++
      u.take (limit A.coefficient A.degree n - (A.atInput n w).w.length) := by
  simp only [atInput,List.take_append,List.length_take]
  rw [show limit A.coefficient A.degree n - min (limit A.coefficient A.degree n) w.length =
    limit A.coefficient A.degree n - w.length by omega]

theorem saturated (n : ℕ) (w u : Message) (h : limit A.coefficient A.degree n ≤ w.length) :
    A.answer n (w ++ u) = A.answer n w := by
  unfold answer
  rw [window]
  simp only [atInput,List.length_take,min_eq_left h,Nat.sub_self,List.take_zero,List.append_nil]

def overhead (x : A.Domain) :=
  (input x).length + elapsed A.printer x + (encode (A.program x.n x.w)).length +
    (A.data x.n + A.work x.n x.w) + A.records x.n x.w + (A.program x.n x.w).length

def instructionBound (x : A.Domain) :=
  A.overhead x + CircuitDefer.cost (A.program x.n x.w) + A.work x.n x.w +
    (2*(A.data x.n + (A.work x.n x.w + A.records x.n x.w) + 2)+1)

def observationBound (x : A.Domain) :=
  (input x).length + elapsed A.observer x + (A.out x.n x.w).length

theorem instruction_poly : Poly Input.n A.instructionBound := by
  have F := fits A.coefficient A.degree
  have W := elapsed_poly A.printer
  have O := A.writer.length F
  have Q := WordAlgorithmJoin.size F A.uniform.data
  have S := WordAlgorithmJoin.size F A.uniform.records
  have D := WordAlgorithmJoin.size F A.uniform.count
  have G := WordAlgorithmJoin.size F (A.uniform.src_cost F)
  have T : Poly Input.n (fun x : A.Domain => A.work x.n x.w) :=
    Q.mono fun _ => Nat.le_add_left _ _
  have M := WordAlgorithmJoin.size F A.retained
  have B := ((((((Poly.add F W).add O).add Q).add S).add D).add G).add T
  exact B.add (((const Input.n 2).mul ((M.add (T.add S)).add (const Input.n 2))).add
    (const Input.n 1))

theorem observation_poly : Poly Input.n A.observationBound := by
  have F := fits A.coefficient A.degree
  exact (Poly.add F (elapsed_poly A.observer)).add (A.reader.length F)

def allowance (n : ℕ) := ceiling A.instruction_poly n + ceiling A.observation_poly n

theorem allowance_poly : Poly id A.allowance :=
  (ceiling_poly A.instruction_poly).add (ceiling_poly A.observation_poly)

/-- The final work row cannot affect earlier controls. -/
def recordBits (n : ℕ) (w : Message) (h : A.Log n w) : Bits (A.history n w) :=
  fun j => h (Fin.natAdd (A.temporary n w) j)

@[simp] theorem recordBits_bits (n : ℕ) (w : Message) (u : Fin (2^A.temporary n w))
    (r : Bits (A.history n w)) : A.recordBits n w (bits u r) = r := by
  funext j
  rw [recordBits,bits,Fin.append_right]

def gateCharge (n : ℕ) (w : Message) (h : A.Log n w) :=
  A.overhead (A.atInput n w) + branch (A.operations n w) (A.recordBits n w h) + A.temporary n w

theorem gateCharge_bits (n : ℕ) (w : Message) (u : Fin (2^A.temporary n w))
    (r : Bits (A.history n w)) :
    A.gateCharge n w (bits u r) =
      A.overhead (A.atInput n w) + branch (A.operations n w) r + A.temporary n w := by
  rw [gateCharge,recordBits_bits]

def readCharge (n : ℕ) (v : Message) :=
  (input (A.atInput n v)).length + A.readTime n v + (A.answer n v).length

def branchCharge (n : ℕ) (w v : Message) (h : A.Log n w) :=
  A.gateCharge n w h + (address h).length + A.readCharge n v

def measuredCharge (n : ℕ) (w v : Message) (h : A.Log n w) :=
  A.branchCharge n w (v ++ address h) h

def graphCharge (n : ℕ) (w v : Message) (h : A.Log n w) :=
  A.gateCharge n w h + (List.ofFn h).length + A.readCharge n (v ++ List.ofFn h)

def labelCharge (n : ℕ) (v : Message) (i : Fin (2^A.data n)) :=
  (encodeNat i.val).length + A.readCharge n (v ++ encodeNat i.val)

theorem gate_room (n : ℕ) (w : Message) (h : A.Log n w) :
    A.gateCharge n w h + (2*(A.data n + A.measured n w + 2)+1)
      ≤ ceiling A.instruction_poly n := by
  apply le_trans _ (dominates A.instruction_poly (A.atInput n w))
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left (branch_le _ _) _) _) _

theorem read_room (n : ℕ) (v : Message) :
    A.readCharge n v ≤ ceiling A.observation_poly n :=
  dominates A.observation_poly (A.atInput n v)

theorem gate_le (n : ℕ) (w : Message) (h : A.Log n w) :
    A.gateCharge n w h ≤ A.allowance n :=
  ((Nat.le_add_right _ _).trans (A.gate_room n w h)).trans (Nat.le_add_right _ _)

theorem read_le (n : ℕ) (v : Message) : A.readCharge n v ≤ A.allowance n :=
  (A.read_room n v).trans (Nat.le_add_left _ _)

theorem branch_le_allowance (n : ℕ) (w v : Message) (h : A.Log n w) :
    A.branchCharge n w v h ≤ A.allowance n := by
  apply Nat.add_le_add _ (A.read_room n v)
  apply le_trans _ (A.gate_room n w h)
  apply Nat.add_le_add_left
  have t : (address h).length ≤ 2*(A.measured n w + 2)+1 := by
    rw [← address_eq h]
    exact address_size _
  omega

theorem measured_le (n : ℕ) (w v : Message) (h : A.Log n w) :
    A.measuredCharge n w v h ≤ A.allowance n :=
  A.branch_le_allowance n w _ h

theorem graph_le (n : ℕ) (w v : Message) (h : A.Log n w) :
    A.graphCharge n w v h ≤ A.allowance n := by
  apply Nat.add_le_add _ (A.read_room n _)
  apply le_trans _ (A.gate_room n w h)
  apply Nat.add_le_add_left
  rw [List.length_ofFn]
  omega

theorem label_le (n : ℕ) (v : Message) (i : Fin (2^A.data n)) :
    A.labelCharge n v i ≤ A.allowance n := by
  apply Nat.add_le_add _ (A.read_room n _)
  have t := address_size i
  have room := A.gate_room n v (blank _)
  omega

/-- The activity flags can describe any stopping pattern. The histories
need not have positive mass, and no size condition is put on transcripts
or on the classical control word. -/
structure SendLog (A : Family) (n j : ℕ) where
  transcript : Transcript
  control : Message
  history : A.Log n (Query.send n j transcript control).encode

structure OpeningLog (A : Family) (n : ℕ) where
  transcript : Transcript
  control : Message
  prepare : A.Log n (Query.prepare n transcript control).encode
  label : Fin (2^A.data n)
  distinguish : A.Log n (Query.read n transcript control).encode

structure Session (A : Family) (P : BitProtocol) (n : ℕ) where
  initial : A.Log n (Query.source n).encode
  send : ∀ j : Fin (P.rounds n), Option (A.SendLog n j.val)
  opening : Option (A.OpeningLog n)

def sendCharge (n j : ℕ) : Option (A.SendLog n j) → ℕ
  | none => 0
  | some e =>
    let w := (Query.send n j e.transcript e.control).encode
    A.measuredCharge n w w e.history

def openingCharge (n : ℕ) : Option (A.OpeningLog n) → ℕ
  | none => 0
  | some e =>
    let p := (Query.prepare n e.transcript e.control).encode
    let l := (Query.label n e.transcript e.control).encode
    let w := (Query.read n e.transcript e.control).encode
    A.gateCharge n p e.prepare + A.labelCharge n l e.label +
      A.measuredCharge n w w e.distinguish

def sessionCharge (P : BitProtocol) (n : ℕ) (s : A.Session P n) :=
  A.gateCharge n (Query.source n).encode s.initial +
    (∑ j : Fin (P.rounds n), A.sendCharge n j.val (s.send j)) + A.openingCharge n s.opening

theorem send_le (n j : ℕ) (e : Option (A.SendLog n j)) :
    A.sendCharge n j e ≤ A.allowance n := by
  cases e with
  | none => exact Nat.zero_le _
  | some e => exact A.measured_le _ _ _ _

theorem opening_le (n : ℕ) (o : Option (A.OpeningLog n)) :
    A.openingCharge n o ≤ 3 * A.allowance n := by
  cases o with
  | none => exact Nat.zero_le _
  | some e =>
    rw [show 3*A.allowance n = A.allowance n + A.allowance n + A.allowance n by omega]
    exact Nat.add_le_add (Nat.add_le_add (A.gate_le _ _ _) (A.label_le _ _ _))
      (A.measured_le _ _ _ _)

def budget (P : BitProtocol) (n : ℕ) := (P.rounds n + 4) * A.allowance n

theorem session_le (P : BitProtocol) (n : ℕ) (s : A.Session P n) :
    A.sessionCharge P n s ≤ A.budget P n := by
  have steps : (∑ j : Fin (P.rounds n), A.sendCharge n j.val (s.send j)) ≤
      P.rounds n * A.allowance n := by
    calc
      _ ≤ ∑ _ : Fin (P.rounds n), A.allowance n :=
        Finset.sum_le_sum (fun j _ => A.send_le n j.val (s.send j))
      _ = _ := by simp
  have init := A.gate_le n (Query.source n).encode s.initial
  have finish := A.opening_le n s.opening
  unfold sessionCharge budget
  rw [Nat.add_mul]
  omega

theorem budget_poly (P : BitProtocol) (p : Poly id P.rounds) : Poly id (A.budget P) :=
  (p.add (const id 4)).mul A.allowance_poly

theorem total (P : BitProtocol) (p : Poly id P.rounds) :
    ∃ c k : ℕ, ∀ n (s : A.Session P n), A.sessionCharge P n s ≤ c*(n+1)^k := by
  obtain ⟨c,k,b⟩ := A.budget_poly P p
  exact ⟨c,k,fun n s => (A.session_le P n s).trans (b n)⟩

/-- A single polynomial allowance covers arbitrary writer and observer
inputs on both ports. The session bound applies to every stopping pattern
with up to one measured send per protocol round. -/
structure Cost (A : Family) : Prop where
  polynomial : Poly id A.allowance
  gate : ∀ n w (h : A.Log n w), A.gateCharge n w h ≤ A.allowance n
  read : ∀ n v, A.readCharge n v ≤ A.allowance n
  arbitrary : ∀ n w v (h : A.Log n w), A.branchCharge n w v h ≤ A.allowance n
  measured : ∀ n w v (h : A.Log n w), A.measuredCharge n w v h ≤ A.allowance n
  label : ∀ n v (i : Fin (2^A.data n)), A.labelCharge n v i ≤ A.allowance n
  count : ∀ P n (s : A.Session P n), A.sessionCharge P n s ≤ (P.rounds n + 4)*A.allowance n
  session : ∀ P : BitProtocol, Poly id P.rounds → Poly id (A.budget P)
  graph : ∀ n w v (h : A.Log n w), A.graphCharge n w v h ≤ A.allowance n

theorem cost : A.Cost :=
  ⟨A.allowance_poly,A.gate_le,A.read_le,A.branch_le_allowance,A.measured_le,A.label_le,
    A.session_le,A.budget_poly,A.graph_le⟩

end
end OwfCommit.CircuitFreshParticipant.Family
