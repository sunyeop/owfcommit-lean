import OwfCommit.Circuits.Adaptive.SenderFamily
import OwfCommit.Circuits.Adaptive.VerifierCost

/-!
# Cost of an adaptive commitment sender

Both fixed TM0 tables inspect a bounded prefix after the unary public
parameter. A send or a final distinguishing operation charges the
actual branch and a separate run of the reader. A coherent label is
charged once on its basis register, with no sum over basis states.
-/
namespace OwfCommit.AdaptiveSender.Family

open AdaptiveVerifier (Control ceiling ceiling_poly dominates branch branch_le)
open UniformTuringMachine (Runs)
open CircuitDefer (record suffix blank)
open CircuitFeedforward (encode)
open FiniteGateSet (basis)
open NPRowCodec (encodeNat encodeNat_length)
open WordAlgorithmGrowth (Poly const)
open SenderMachine (Query)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 2500

section Address
variable {s : ℕ}

theorem record_value (h : Bits s) : (record h).val = 4 * (basis s h).val := by
  have z : basis 2 (blank 2) = 0 := CircuitBorn.zero_index 2
  rw [record,CanonicalFlagCoordinates.basis_append_val,z]
  simp [Nat.mul_comm]

theorem suffix_value (i : Fin (2^s)) : (suffix i).val = 4 * i.val := by
  rw [suffix,record_value,Equiv.apply_symm_apply]

theorem index_lt (i : Fin (2^s)) : 4 * i.val < 2^(s+2) :=
  (suffix_value i) ▸ (suffix i).isLt

theorem address_size (i : Fin (2^s)) : (encodeNat i.val).length ≤ 2*s+1 := by
  have h : Nat.clog 2 (i.val+1) ≤ s := Nat.clog_le_of_le_pow i.isLt
  rw [encodeNat_length]
  omega

theorem observation_size (i : Fin (2^s)) :
    (encodeNat (4 * i.val)).length ≤ 2*(s+2)+1 := by
  rw [← suffix_value]
  exact address_size _

end Address

variable (A : Family)

abbrev Log (n : ℕ) (w : Message) := Bits (A.records n (A.atInput n w).w)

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
  (input x).length + A.printer.clock x.n + (encode (A.program x.n x.w)).length +
    A.data x.n + A.records x.n x.w + (A.program x.n x.w).length

def instructionBound (x : A.Domain) :=
  A.overhead x + CircuitDefer.cost (A.program x.n x.w) +
    (2*(A.data x.n + A.records x.n x.w + 2)+1)

def observationBound (x : A.Domain) :=
  (input x).length + A.observer.clock x.n + (A.out x.n x.w).length

theorem instruction_poly : Poly Input.n A.instructionBound := by
  have F := fits A.coefficient A.degree
  have W := A.printer.poly.restrict (Input.n (c := A.coefficient) (k := A.degree))
  have O := A.writer.length F
  have Q := WordAlgorithmJoin.size F A.uniform.data
  have S := WordAlgorithmJoin.size F A.uniform.records
  have D := WordAlgorithmJoin.size F A.uniform.count
  have G := WordAlgorithmJoin.size F (A.uniform.src_cost F)
  have B := (((((Poly.add F W).add O).add Q).add S).add D).add G
  exact B.add (((const Input.n 2).mul ((Q.add S).add (const Input.n 2))).add (const Input.n 1))

theorem observation_poly : Poly Input.n A.observationBound := by
  have F := fits A.coefficient A.degree
  exact (Poly.add F (A.observer.poly.restrict Input.n)).add (A.reader.length F)

def allowance (n : ℕ) := ceiling A.instruction_poly n + ceiling A.observation_poly n

theorem allowance_poly : Poly id A.allowance :=
  (ceiling_poly A.instruction_poly).add (ceiling_poly A.observation_poly)

def gateCharge (n : ℕ) (w : Message) (h : A.Log n w) :=
  A.overhead (A.atInput n w) + branch (A.operations n w) h

def readCharge (n : ℕ) (v : Message) :=
  (input (A.atInput n v)).length + A.observer.clock n + (A.answer n v).length

def branchCharge (n : ℕ) (w v : Message) (h : A.Log n w) :=
  A.gateCharge n w h + (encodeNat (record h).val).length + A.readCharge n v

def measuredCharge (n : ℕ) (w v : Message) (h : A.Log n w) :=
  A.branchCharge n w (v ++ encodeNat (record h).val) h

def labelCharge (n : ℕ) (v : Message) (i : Fin (2^A.data n)) :=
  (encodeNat i.val).length + A.readCharge n (v ++ encodeNat i.val)

theorem gate_room (n : ℕ) (w : Message) (h : A.Log n w) :
    A.gateCharge n w h + (2*(A.data n + A.records n (A.atInput n w).w + 2)+1)
      ≤ ceiling A.instruction_poly n := by
  apply le_trans _ (dominates A.instruction_poly (A.atInput n w))
  exact Nat.add_le_add_right (Nat.add_le_add_left (branch_le _ _) _) _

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
  have t := address_size (record h)
  omega

theorem measured_le (n : ℕ) (w v : Message) (h : A.Log n w) :
    A.measuredCharge n w v h ≤ A.allowance n :=
  A.branch_le_allowance n w _ h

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
inputs. The last two fields apply to every protocol and every stopping
pattern with up to one measured send per protocol round. -/
structure Cost (A : Family) : Prop where
  polynomial : Poly id A.allowance
  gate : ∀ n w (h : A.Log n w), A.gateCharge n w h ≤ A.allowance n
  read : ∀ n v, A.readCharge n v ≤ A.allowance n
  arbitrary : ∀ n w v (h : A.Log n w), A.branchCharge n w v h ≤ A.allowance n
  measured : ∀ n w v (h : A.Log n w), A.measuredCharge n w v h ≤ A.allowance n
  label : ∀ n v (i : Fin (2^A.data n)), A.labelCharge n v i ≤ A.allowance n
  count : ∀ P n (s : A.Session P n), A.sessionCharge P n s ≤ (P.rounds n + 4)*A.allowance n
  session : ∀ P : BitProtocol, Poly id P.rounds → Poly id (A.budget P)

theorem cost : A.Cost :=
  ⟨A.allowance_poly,A.gate_le,A.read_le,A.branch_le_allowance,A.measured_le,A.label_le,
    A.session_le,A.budget_poly⟩

end
end OwfCommit.AdaptiveSender.Family
