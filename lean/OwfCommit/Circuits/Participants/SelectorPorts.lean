import OwfCommit.Circuits.Participants.SelectorDirect

/-!
# Running a measured port from the actual NAND outputs

The two decoders supply header bits and individual switch settings. The
operator is the product on this array. The bounds on its active prefix,
its unitarity, and the register dimension are proved statically. They
are proofs in Prop and require no runtime tests on matrices.
-/

namespace OwfCommit.CircuitSelector

open CircuitGates (Circuit)
open CircuitModel (Preparation Port crop)
open WordAlgorithmFrame (leading)
open VerifierInputField (after)
open StackProgramUnary (ones)
open FiniteGateSet (Local)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 2000

namespace Controls

variable (D : Controls) (u : Message)

def received := (D.status.run u).headD false
def accepted := ((D.status.run u).drop 1).headD false
def memory := leading ((D.status.run u).drop 2)
def env := (after ((D.status.run u).drop 2)).length
def width := D.memory u + D.env u

def array (Q : ℕ) : Circuit Q :=
  ⟨Q,fun k g b => (D.switches.run (address u k g b)).headD false⟩

structure Valid (Q : ℕ) : Prop where
  fit : D.accepted u = true → D.width u ≤ Q
  active : ∀ h : D.accepted u = true, crop (fit h) (D.array u Q) ∈
    Matrix.unitaryGroup (Fin (2^D.width u)) ℂ

private def preparePrefix {p q Q : ℕ} (C : Circuit Q) (le : p ≤ q) (fit : q ≤ Q)
    (unit : crop fit C ∈ Matrix.unitaryGroup (Fin (2^q)) ℂ) : Preparation :=
  ⟨p,onPrefix le ⟨crop fit C,unit⟩⟩

def prepared (Q : ℕ) (ok : D.Valid u Q) : Option Preparation :=
  if h : D.accepted u = true then
    some (preparePrefix (D.array u Q) (Nat.le_add_right _ _) (ok.fit h) (ok.active h))
  else none

def start (Q : ℕ) (ok : D.Valid u Q) : Preparation :=
  (D.prepared u Q ok).getD ⟨0,Port.idle 1⟩

def usePort (d : ℕ) (packet : Option Preparation)
    (dim : ∀ z, packet = some z → 2^z.bits = d) : Option (Port d) :=
  match packet with
  | none => none
  | some z => some (dim z rfl ▸ z.port)

private theorem use_none {d : ℕ} {z : Option Preparation} (e : z = none)
    (dim : ∀ p, z = some p → 2^p.bits = d) : usePort d z dim = none := by
  subst z
  rfl

private theorem use_some {d : ℕ} {z : Option Preparation} {p : Preparation} (e : z = some p)
    (ok : 2^p.bits = d) (dim : ∀ a, z = some a → 2^a.bits = d) :
    usePort d z dim = some (ok ▸ p.port) := by
  subst z
  rfl

private theorem unitary_transfer {q t Q : ℕ} {A B : Circuit Q}
    (e : q = t) (same : A = B) (left : q ≤ Q) (right : t ≤ Q)
    (h : crop right B ∈ Matrix.unitaryGroup (Fin (2^t)) ℂ) :
    crop left A ∈ Matrix.unitaryGroup (Fin (2^q)) ℂ := by
  subst t B
  exact h

private theorem prepare_transfer {p q r t Q : ℕ} {A B : Circuit Q}
    {a : p ≤ q} {b : r ≤ t} {left : q ≤ Q} {right : t ≤ Q}
    {U : crop left A ∈ Matrix.unitaryGroup (Fin (2^q)) ℂ}
    {V : crop right B ∈ Matrix.unitaryGroup (Fin (2^t)) ℂ}
    (e : p = r) (f : q = t) (same : A = B) :
    preparePrefix A a left U = preparePrefix B b right V := by
  subst r t B
  rfl

namespace Describes

variable {D u} {j : Job} (h : D.Describes u j)
include h

theorem status :
    D.received u = j.received ∧ D.accepted u = decide j.Good ∧
      D.memory u = j.bits ∧ D.env u = j.env := by
  simp [received,accepted,memory,env,h.header,Job.header,ones]

theorem good : D.accepted u = true ↔ j.Good := by
  rw [h.status.2.1,decide_eq_true_eq]

theorem width_eq (ok : j.Good) : D.width u = j.block.qubits := by
  rw [width,h.status.2.2.1,h.status.2.2.2,Job.bits,Job.env,ite_eq_left ok,ite_eq_left ok]
  exact Nat.add_sub_of_le ok.2.2.2.1

/-- Reassemble the Boolean outputs and recover the whole fixed circuit
including the disabled locations, before taking a matrix product. -/
theorem array_eq : D.array u j.limit = j.circuit := by
  have masks : (fun (k : Fin j.limit) (g : Local j.limit) b =>
      (D.switches.run (address u k g b)).headD false) = j.circuit.enabled := by
    funext k g b
    rw [h.enable]
    rfl
  exact congrArg (fun f => (⟨j.limit,f⟩ : Circuit j.limit)) masks

theorem valid : D.Valid u j.limit := by
  have le (a : D.accepted u = true) : D.width u ≤ j.limit :=
    (h.width_eq (h.good.mp a)).le.trans (j.width (h.good.mp a))
  exact ⟨le,fun a => unitary_transfer (h.width_eq (h.good.mp a)) h.array_eq
    (le a) (j.width (h.good.mp a)) (j.active (h.good.mp a))⟩

theorem prepared_ok (ok : j.Good) :
    D.prepared u j.limit h.valid = some ⟨j.memory,j.port ok⟩ := by
  rw [prepared,dite_eq_left (h.good.mpr ok),j.port_eq]
  apply congrArg some
  have bits : D.memory u = j.memory := h.status.2.2.1.trans (ite_eq_left ok)
  exact prepare_transfer (a := Nat.le_add_right _ _) (b := ok.2.2.2.1)
    (V := j.active ok) bits (h.width_eq ok) h.array_eq

theorem prepared_none (bad : ¬ j.Good) : D.prepared u j.limit h.valid = none := by
  rw [prepared,dite_eq_right (mt h.good.mp bad)]

theorem start_eq : D.start u j.limit h.valid = j.prepare := by
  by_cases ok : j.Good
  · rw [start,h.prepared_ok ok,Job.prepare,dite_eq_left ok]
    rfl
  · rw [start,h.prepared_none ok,Job.prepare,dite_eq_right ok]
    rfl

variable {d : ℕ}

theorem port_dim (dim : j.Good → 2^j.memory = d) :
    ∀ z, D.prepared u j.limit h.valid = some z → 2^z.bits = d := by
  intro z e
  by_cases ok : j.Good
  · rw [h.prepared_ok ok] at e
    cases e
    exact dim ok
  · rw [h.prepared_none ok] at e
    contradiction

theorem use_eq (dim : j.Good → 2^j.memory = d) :
    usePort d (D.prepared u j.limit h.valid) (h.port_dim dim) = j.select d dim := by
  by_cases ok : j.Good
  · rw [Job.select,dite_eq_left ok]
    exact use_some (h.prepared_ok ok) (dim ok) _
  · rw [Job.select,dite_eq_right ok]
    exact use_none (h.prepared_none ok) _

theorem failure (bad : ¬ j.Good) :
    (D.array u j.limit).matrix = 1 ∧
      ∀ (k : Fin j.limit) (g : Local j.limit) (b : Bool),
        D.switches.run (address u k g b) = [false] := by
  rw [h.array_eq]
  exact ⟨j.identity bad,fun k g b => (h.enable k g b).trans (by rw [j.inactive bad])⟩

end Describes
end Controls

end
end OwfCommit.CircuitSelector
