import OwfCommit.Protocol.HonestImplementation.Scale

/-! Account for the actual number of steps, input bits and output bits of the four finite transducers. -/
namespace OwfCommit.HonestImplementationRuntime

open StackProgramCode StackProgramCompose WordAlgorithmGrowth
open WordAlgorithmTrace (record)
open HonestImplementationWire (RunsOn Implementation encode_len)
open UniformWordMachine (Machine Result)
open HonestImplementationScale (Scale LiveScale)
open HonestArgumentCost (LocalCosts Polynomial)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def volume (M : Machine) (k : ℕ) := k + 2 * M.fuel k

def Timed (M : Machine) (input result : Word) (cost : ℕ) : Prop :=
  ∃ y : Result, M.run input.length input = some y ∧ y.output = result ∧
    input.length + y.steps + y.output.length ≤ cost

theorem metered {M : Machine} {u v : Word} {k : ℕ} (ok : Outputs M u.length u v)
    (le : u.length ≤ k) : Timed M u v (volume M k) ∧ v.length ≤ M.fuel k := by
  obtain ⟨y,run,eq⟩ := ok
  have G := M.run_bounds run
  have T := G.2.trans (StackProgramCompose.monotone M le)
  have U := G.1.trans T
  refine ⟨⟨y,run,eq,?_⟩,eq ▸ U⟩
  unfold volume
  omega

variable {P : BitProtocol} (D : Scale P) (I : Implementation P)

def base (n : ℕ) := n + 2 * D.extent n + 2*(P.senderCoins n + P.receiverCoins n) + 4

def allowance (n : ℕ) :=
  I.send.fuel (base D n) + I.opening.fuel (base D n) + D.extent n

def full (n : ℕ) := base D n + allowance D I n

theorem poly_base : Poly id (base D) :=
  (((self id).add ((const _ 2).mul D.polynomial)).add
    ((const _ 2).mul (D.sender.add D.receiver))).add (const _ 4)

theorem poly_allowance : Poly id (allowance D I) :=
  (((poly_base D).fuel I.send).add ((poly_base D).fuel I.opening)).add D.polynomial

theorem poly_full : Poly id (full D I) := (poly_base D).add (poly_allowance D I)

theorem poly_volume (M : Machine) {k : ℕ → ℕ} (h : Poly id k) :
    Poly id (fun n => volume M (k n)) :=
  h.add ((const _ 2).mul (h.fuel M))

def Called (M : Machine) (n : ℕ) (t : Transcript) (b : Bool) (tape arg output : Word) (k : ℕ) :=
  Timed M (HonestImplementationWire.encode n t b tape arg) output k

theorem send (n : ℕ) (t : Transcript) (b : Bool) (s : Bits (P.senderCoins n))
    (h : (record t).length ≤ D.extent n) :
    Called I.send n t b (List.ofFn s) [] (P.send n b s t) (volume I.send (base D n)) ∧
      (P.send n b s t).length ≤ allowance D I n := by
  have le : (HonestImplementationWire.encode n t b (List.ofFn s) []).length ≤ base D n := by
    rw [encode_len,List.length_ofFn,List.length_nil,base]
    omega
  have T := metered (I.send_ok n b s t) le
  exact ⟨T.1,T.2.trans (by unfold allowance; omega)⟩

theorem opening (n : ℕ) (t : Transcript) (b : Bool) (s : Bits (P.senderCoins n))
    (h : (record t).length ≤ D.extent n) :
    Called I.opening n t b (List.ofFn s) [] (P.openBit n b s t) (volume I.opening (base D n)) ∧
      (P.openBit n b s t).length ≤ allowance D I n := by
  have le : (HonestImplementationWire.encode n t b (List.ofFn s) []).length ≤ base D n := by
    rw [encode_len,List.length_ofFn,List.length_nil,base]
    omega
  have T := metered (I.opening_ok n b s t) le
  exact ⟨T.1,T.2.trans (by unfold allowance; omega)⟩

theorem reply (n : ℕ) (t : Transcript) (r : Bits (P.receiverCoins n)) (m : Word)
    (h : (record t).length ≤ D.extent n) (hm : m.length ≤ allowance D I n) :
    Called I.reply n t false (List.ofFn r) m (P.reply n r t m) (volume I.reply (full D I n)) := by
  have le : (HonestImplementationWire.encode n t false (List.ofFn r) m).length ≤ full D I n := by
    rw [encode_len,List.length_ofFn,full,base]
    omega
  exact (metered (I.reply_ok n r t m) le).1

theorem verify (n : ℕ) (t : Transcript) (b : Bool) (w : Word)
    (h : (record t).length ≤ D.extent n) (hw : w.length ≤ allowance D I n) :
    Called I.verify n t b [] w [P.verify n t b w] (volume I.verify (full D I n)) := by
  have le : (HonestImplementationWire.encode n t b [] w).length ≤ full D I n := by
    rw [encode_len,List.length_nil,full,base]
    omega
  exact (metered (I.verify_ok n t b w) le).1

end OwfCommit.HonestImplementationRuntime
