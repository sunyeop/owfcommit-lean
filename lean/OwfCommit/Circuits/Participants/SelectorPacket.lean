import OwfCommit.Circuits.Uniform.Network
import OwfCommit.Simulation.VerifierInput.Source

/-!
# From raw packets to fixed arrays

The private dimension is supplied in ordinary binary, least significant bit
first. At budget Q only the first Q+2 digits are read. A longer binary
string cannot describe any dimension supported by the array. Boot packets
instead carry their own unary private width. Invalid calls and invalid starts
disable every gate, including the cases of exhausted control and excess size.
-/

namespace OwfCommit.CircuitSelector

open GateStream (Block decode)
open VerifierInputBlock (candidate recover)
open CircuitModel (Port Preparation install call boot array pair)
open CircuitGates (Circuit place place_active place_matrix)
open CircuitBorn (widen widen_length)
open UniformInverter (PhysicalStep)
open StackProgramUnary (ones)
open WordAlgorithmFrame (leading)
open VerifierInputField (after)
open WordAlgorithmPair (pack)
open FiniteGateSet (Local)
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 1800

def binary (d : ℕ) : Message :=
  if d = 0 then [] else decide (d % 2 = 1) :: binary (d / 2)
termination_by d
decreasing_by omega

def value (u : Message) := u.foldr (fun b k => b.toNat + 2*k) 0

theorem value_binary (d : ℕ) : value (binary d) = d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rw [binary]
    split
    · subst d
      rfl
    · change (decide (d % 2 = 1)).toNat + 2*value (binary (d/2)) = d
      rw [ih _ (by omega)]
      by_cases e : d % 2 = 1 <;> simp [e] <;> omega

def code (p : ℕ) : Message := List.replicate p false ++ [true]

theorem binary_pow (p : ℕ) : binary (2^p) = code p := by
  induction p with
  | zero =>
    rw [pow_zero,binary,ite_eq_right (by decide)]
    change true :: binary 0 = _
    rw [binary,ite_eq_left rfl]
    rfl
  | succ p ih =>
    rw [pow_succ,binary,ite_eq_right (by positivity),Nat.mul_mod_left,Nat.mul_div_cancel _ (by decide),ih]
    simp [code,List.replicate_succ]

def low (Q d : ℕ) : Message := (binary d).take (Q+2)
def exponent (v : Message) := v.length - 1
def power (v : Message) := v = code (exponent v)

theorem width_exact {Q d : ℕ} (valid : power (low Q d)) (fits : exponent (low Q d) ≤ Q) :
    2^exponent (low Q d) = d := by
  have len : (binary d).length ≤ Q+1 := by
    simp only [exponent,low,List.length_take] at fits
    omega
  have eq : binary (2^exponent (low Q d)) = binary d := by
    rw [binary_pow,← show low Q d = _ from valid,low,List.take_of_length_le (by omega)]
  exact (value_binary _).symm.trans ((congrArg value eq).trans (value_binary _))

theorem low_pow {Q p : ℕ} (h : p ≤ Q) :
    power (low Q (2^p)) ∧ exponent (low Q (2^p)) = p := by
  have len : (code p).length ≤ Q+2 := by simp [code]; omega
  rw [low,binary_pow,List.take_of_length_le len]
  simp [power,exponent,code]

structure Job where
  limit : ℕ
  received : Bool
  valid : Bool
  memory : ℕ
  bytes : Message

namespace Job

variable (j : Job)

def block := candidate j.bytes

abbrev Good : Prop :=
  j.received = true ∧ j.valid = true ∧ (decode j.bytes).isSome = true ∧
    j.memory ≤ j.block.qubits ∧ j.block.size ≤ j.limit

theorem width (h : j.Good) : j.block.qubits ≤ j.limit := by
  have room := h.2.2.2.2
  unfold Block.size at room
  omega

def steps : List (PhysicalStep j.limit) :=
  if h : j.Good then widen j.block.forward (j.width h) else []

def circuit := place j.limit j.steps

theorem circuit_eq (h : j.Good) :
    j.circuit = array j.limit j.limit (j.width h) j.block.forward := by
  rw [circuit,steps,dite_eq_left h]
  rfl

theorem entry (h : j.Good) (i k : Fin (2^j.block.qubits))
    (r s : Fin (2^(j.limit-j.block.qubits))) :
    j.circuit.matrix (pair (j.width h) i r) (pair (j.width h) k s) =
      if r = s then SimulatorCost.run j.block.forward i k else 0 := by
  have room := h.2.2.2.2
  unfold Block.size at room
  rw [j.circuit_eq h,CircuitModel.array_entry _ _ (by omega)]

theorem inactive (bad : ¬ j.Good) (k : Fin j.limit) (g : Local j.limit) (b : Bool) :
    j.circuit.enabled k g b = false := by
  apply Bool.eq_false_iff.mpr
  change ¬ (place j.limit j.steps).enabled k g b = true
  rw [place_active,steps,dite_eq_right bad]
  simp

theorem identity (bad : ¬ j.Good) : j.circuit.matrix = 1 := by
  rw [circuit,steps,dite_eq_right bad,place_matrix _ _ (by simp)]
  rfl

def port (h : j.Good) : Port (2^j.memory) :=
  install j.limit j.memory j.block h.2.2.2.1 h.2.2.2.2

def prepare : Preparation :=
  if h : j.Good then ⟨j.memory,j.port h⟩ else ⟨0,Port.idle 1⟩

def select (d : ℕ) (dim : j.Good → 2^j.memory = d) : Option (Port d) :=
  if h : j.Good then some (dim h ▸ j.port h) else none

def bits := if j.Good then j.memory else 0
def env := if j.Good then j.block.qubits - j.memory else 0

def header : Message :=
  j.received :: decide j.Good :: pack j.bits (ones j.env)

theorem prepare_bits : j.prepare.bits = j.bits := by
  unfold prepare bits
  split <;> rfl

theorem port_env (h : j.Good) : (j.port h).env = j.env := by
  rw [env,ite_eq_left h]
  rfl

theorem select_enabled (d : ℕ) (dim : j.Good → 2^j.memory = d) :
    (j.select d dim).isSome = decide j.Good := by
  unfold select
  split
  · exact (decide_eq_true ‹_›).symm
  · exact (decide_eq_false ‹_›).symm

end Job

def initial (Q : ℕ) (packet : Option Message) : Job :=
  let u := packet.getD []
  ⟨Q,packet.isSome,decide (leading u < u.length),leading u,after u⟩

def invoke (Q d : ℕ) (packet : Option Message) : Job :=
  ⟨Q,packet.isSome,decide (power (low Q d)),exponent (low Q d),packet.getD []⟩

theorem dimension (Q d : ℕ) (packet : Option Message) (h : (invoke Q d packet).Good) :
    2^(invoke Q d packet).memory = d :=
  width_exact (Q := Q) (of_decide_eq_true h.2.1)
    (h.2.2.2.1.trans ((invoke Q d packet).width h))

private theorem parsed {v : Message} {b : Block} (e : decode v = some b) :
    candidate v = b := by
  rw [CanonicalGateStream.encode_of_decode e,recover]

theorem initial_eq (Q : ℕ) (packet : Option Message) :
    (initial Q packet).prepare = boot Q packet := by
  cases packet with
  | none => simp [initial,Job.prepare,Job.Good,boot]
  | some v =>
    by_cases head : leading v < v.length
    · cases e : decode (after v) with
      | none => simp [initial,Job.prepare,Job.Good,boot,VerifierInputSource.unary_total,head,e]
      | some b =>
        by_cases fit : leading v ≤ b.qubits <;> by_cases room : b.size ≤ Q <;>
          simp [initial,Job.prepare,Job.Good,Job.port,Job.block,boot,
            VerifierInputSource.unary_total,head,e,parsed e,fit,room]
    · simp [initial,Job.prepare,Job.Good,boot,VerifierInputSource.unary_total,head]

theorem invoke_ready {Q d : ℕ} {v : Message} {b : Block} (e : decode v = some b) :
    (invoke Q d (some v)).Good ↔
      2^Nat.clog 2 d = d ∧ Nat.clog 2 d ≤ b.qubits ∧ b.size ≤ Q := by
  constructor
  · intro h
    have dim := dimension Q d (some v) h
    have width : Nat.clog 2 d = (invoke Q d (some v)).memory := by
      conv_lhs => rw [← dim,Nat.clog_pow _ _ Nat.one_lt_two]
    rw [width]
    have room := h.2.2.2
    simp only [Job.block,invoke,Option.getD_some,parsed e] at room
    exact ⟨dim,room⟩
  · rintro ⟨dim,fit,room⟩
    have enough : Nat.clog 2 d ≤ Q := by unfold Block.size at room; omega
    have r : power (low Q d) ∧ exponent (low Q d) = Nat.clog 2 d := by
      have ok := low_pow enough
      rwa [dim] at ok
    simp [invoke,Job.Good,Job.block,r.1,r.2,e,parsed e,fit,room]

private theorem install_cast {Q d p k : ℕ} {b : Block}
    {hp : p ≤ b.qubits} {hk : k ≤ b.qubits} {room : b.size ≤ Q}
    {e : 2^p = d} {f : 2^k = d} (h : p = k) :
    (e ▸ install Q p b hp room : Port d) = (f ▸ install Q k b hk room : Port d) := by
  subst k
  rfl

theorem invoke_eq (Q d : ℕ) (packet : Option Message) :
    (invoke Q d packet).select d (dimension Q d packet) = call Q d packet := by
  cases packet with
  | none => simp [Job.select,invoke,Job.Good,call]
  | some v =>
    cases e : decode v with
    | none => simp [Job.select,invoke,Job.Good,call,e]
    | some b =>
      by_cases h : (invoke Q d (some v)).Good
      · obtain ⟨dim,fit,room⟩ := (invoke_ready e).mp h
        have width : exponent (low Q d) = Nat.clog 2 d := by
          have he := dimension Q d _ h
          conv_rhs => rw [← he,Nat.clog_pow _ _ Nat.one_lt_two]
          rfl
        rw [Job.select,dite_eq_left h]
        simp [call,e,dim,fit,room,Job.port,Job.block,invoke,parsed e]
        exact install_cast width
      · rw [Job.select,dite_eq_right h]
        rw [invoke_ready e] at h
        by_cases dim : 2^Nat.clog 2 d = d <;> by_cases fit : Nat.clog 2 d ≤ b.qubits <;>
          by_cases room : b.size ≤ Q <;> simp_all [call]

theorem invoke_enabled (Q d : ℕ) (packet : Option Message) :
    decide (invoke Q d packet).Good = (call Q d packet).isSome := by
  rw [← invoke_eq]
  exact ((invoke Q d packet).select_enabled _ _).symm


/-- Construct a measured port directly from the private width and a
unitary on the active prefix of the array. -/
def onPrefix {p q : ℕ} (fit : p ≤ q) (U : Matrix.unitaryGroup (Fin (2^q)) ℂ) : Port (2^p) :=
  let e := q-p
  let dim : 2^q = 2^p * 2^e := by rw [← pow_add,Nat.add_sub_of_le fit]
  ⟨e,⟨fun i => finProdFinEquiv (i,0),fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)⟩,
    dim ▸ U⟩

theorem Job.active (j : Job) (h : j.Good) :
    CircuitModel.crop (j.width h) j.circuit ∈ Matrix.unitaryGroup (Fin (2^j.block.qubits)) ℂ := by
  rw [j.circuit_eq h]
  have room := h.2.2.2.2
  unfold Block.size at room
  exact (CircuitModel.activeUnitary (t := j.limit) (j.width h) j.block.forward
    (by omega)).property

/-- The installed port uses exactly the operator selected by the enable
bits, with each idle spectator fixed to zero on both sides. -/
theorem Job.port_eq (j : Job) (h : j.Good) :
    j.port h = onPrefix h.2.2.2.1 ⟨CircuitModel.crop (j.width h) j.circuit,j.active h⟩ := by
  have room := h.2.2.2.2
  unfold Block.size at room
  let U := CircuitModel.activeUnitary (t := j.limit) (j.width h) j.block.forward (by omega)
  change onPrefix h.2.2.2.1 U = _
  apply congrArg
  apply Subtype.ext
  change CircuitModel.crop (j.width h) (array j.limit j.limit (j.width h) j.block.forward) =
    CircuitModel.crop (j.width h) j.circuit
  rw [j.circuit_eq h]

theorem initial_ready {Q : ℕ} {packet : Option Message} :
    (initial Q packet).Good ↔ ∃ v p tail b, packet = some v ∧
      GraphWire.readUnary v = some (p,tail) ∧ decode tail = some b ∧ p ≤ b.qubits ∧ b.size ≤ Q := by
  cases packet with
  | none => simp [initial,Job.Good]
  | some v =>
    by_cases head : leading v < v.length
    · cases e : decode (after v) with
      | none => simp [initial,Job.Good,VerifierInputSource.unary_total,head,e]
      | some b => simp [initial,Job.Good,Job.block,VerifierInputSource.unary_total,head,e,parsed e]
    · simp [initial,Job.Good,VerifierInputSource.unary_total,head]

end
end OwfCommit.CircuitSelector
