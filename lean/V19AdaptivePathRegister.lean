import V19AdaptiveVerifierProgram

/-! A fine verifier record uses the actual loaded word's environment.
Pad its basis label to the gate clock, then store the path in fixed slots
with a length header that distinguishes zero outcomes from unused slots. -/
namespace OwfCommit.V19AdaptivePathRegister

open ClassicalInteraction V19AdaptiveVerifierProgram V19AdaptiveVerifierQuery V19SharedOpening
open HamiltonianProtocol MatrixGuess MatrixSessionHybrid

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

noncomputable section

/-- A refused query has an identity operation and no fresh environment. -/
def env (A : Program) (q : Query) : ℕ :=
  ((load A q).map (fun W => W.env)).getD 0

@[simp] theorem env_loaded (A : Program) (q : Query) {W : Word q.round.d q.round.d}
    (ready : load A q = some W) : env A q = W.env := by simp [env,ready]

@[simp] theorem env_refused (A : Program) (q : Query) (refused : load A q = none) :
    env A q = 0 := by simp [env,refused]

theorem env_le (A : Program) (q : Query) : env A q ≤ A.gates.fuel q.round.n := by
  cases ready : load A q with
  | none => rw [env_refused A q ready]; exact Nat.zero_le _
  | some W => rw [env_loaded A q ready]; exact (Nat.le_add_right _ _).trans (load_size A q ready)

theorem reply_challenge_outcomes (A : Program) (q : Query) {W : Word q.round.d q.round.d}
    (ready : load A q = some W) : (measure A q W).outcomes = 2^env A q := by
  rw [env_loaded A q ready]
  rfl

/-- Terminal delivery and abort use the same environment width accounting.
A refused terminal call has only the rank-one identity label. -/
theorem terminal_outcomes (A : Program) (q : Query) :
    (terminal A q).rank () = 2^env A q := by
  cases ready : load A q with
  | none => rw [terminal,ready,env_refused A q ready]; rfl
  | some W => rw [terminal,ready,env_loaded A q ready]; rfl

def pad (A : Program) (q : Query) : Fin (2^env A q) ↪ Fin (2^A.gates.fuel q.round.n) :=
  Fin.castLEEmb (Nat.pow_le_pow_right (by decide) (env_le A q))

def padOutcome (A : Program) (q : Query) {W : Word q.round.d q.round.d}
    (ready : load A q = some W) : Fin (2^W.env) ↪ Fin (2^A.gates.fuel q.round.n) :=
  Fin.castLEEmb (Nat.pow_le_pow_right (by decide) ((Nat.le_add_right _ _).trans (load_size A q ready)))

@[simp] theorem padOutcome_val (A : Program) (q : Query) {W : Word q.round.d q.round.d}
    (ready : load A q = some W) (i : Fin (2^W.env)) :
    (padOutcome A q ready i).val = i.val := rfl

end

abbrev Record (slots cap : ℕ) := {xs : List (Fin (2^cap)) // xs.length ≤ slots}

/-- Each used slot stores exactly the cap in bits. The length header makes
all early stops distinct, including when the last used label is zero. -/
def width (slots cap : ℕ) : ℕ :=
  Nat.clog 2 (slots+1) + slots*cap

private def count {slots cap : ℕ} (xs : Record slots cap) : Fin (slots+1) :=
  ⟨xs.val.length,Nat.lt_succ_of_le xs.property⟩

private theorem countFit (slots : ℕ) : slots+1 ≤ 2^Nat.clog 2 (slots+1) :=
  Nat.le_pow_clog (by decide) _

private def header {slots cap : ℕ} (xs : Record slots cap) : Bits (Nat.clog 2 (slots+1)) :=
  (V19FiniteGateSet.basis _).symm (Fin.castLE (countFit slots) (count xs))

private def digit {slots cap : ℕ} (xs : Record slots cap) (s : Fin slots) : Fin (2^cap) :=
  xs.val[s.val]?.getD 0

private def outcomeBits {slots cap : ℕ} (xs : Record slots cap) : Bits (slots*cap) := fun i =>
  let (s,b) := finProdFinEquiv.symm i
  (V19FiniteGateSet.basis cap).symm (digit xs s) b

def bits {slots cap : ℕ} (xs : Record slots cap) : Bits (width slots cap) :=
  Fin.append (header xs) (outcomeBits xs)

theorem bits_injective (slots cap : ℕ) : Function.Injective (@bits slots cap) := by
  intro xs ys same
  have headers : header xs = header ys := by
    funext i
    simpa only [bits,Fin.append_left] using congrFun same (Fin.castAdd (slots*cap) i)
  have lengths : xs.val.length = ys.val.length := by
    have sameCount := (V19FiniteGateSet.basis (Nat.clog 2 (slots+1))).symm.injective headers
    exact congrArg Fin.val sameCount
  have block (s : Fin slots) : digit xs s = digit ys s := by
    apply (V19FiniteGateSet.basis cap).symm.injective
    funext i
    simpa only [bits,Fin.append_right,outcomeBits,Equiv.symm_apply_apply] using
      congrFun same (Fin.natAdd (Nat.clog 2 (slots+1)) (finProdFinEquiv (s,i)))
  apply Subtype.ext
  apply List.ext_getElem lengths
  intro i hx hy
  have stored := block ⟨i,hx.trans_le xs.property⟩
  simpa only [digit,List.getElem?_eq_getElem hx,List.getElem?_eq_getElem hy,Option.getD_some] using stored

/-- Radix basis coordinate for an early-stopped sequence of fine labels. -/
def encode (slots cap : ℕ) : Record slots cap ↪ Fin (2^width slots cap) :=
  (⟨bits,bits_injective slots cap⟩ : Record slots cap ↪ Bits (width slots cap)).trans
    (V19FiniteGateSet.basis _).toEmbedding

/-- The trace stops at the first missing reply, which still counts as an
invocation of the verifier. -/
def replyCalls {Reply : Type} : {k : ℕ} → PublicTrace Reply k → ℕ
  | 0, _ => 0
  | _+1, (_,none) => 1
  | _+1, (_,some (_,rest)) => 1+replyCalls rest

theorem replyCalls_le {Reply : Type} {k : ℕ} (trace : PublicTrace Reply k) :
    replyCalls trace ≤ k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rcases trace with ⟨_,_ | ⟨_,rest⟩⟩
    · exact Nat.le_add_left 1 k
    · change 1+replyCalls rest ≤ k+1
      simpa only [Nat.add_comm] using Nat.add_le_add_left (ih rest) 1

/-- As in the native session tree, an aborted trace prevents later edges
from calling the verifier. -/
def commitmentCalls {Reply : Type} {k : ℕ} : List (PublicTrace Reply k) → ℕ
  | [] => 0
  | trace::rest => replyCalls trace + if MatrixSessionHybrid.PublicTrace.aborted trace then 0 else commitmentCalls rest

theorem commitmentCalls_le {Reply : Type} {k : ℕ} (traces : List (PublicTrace Reply k)) :
    commitmentCalls traces ≤ traces.length*k := by
  induction traces with
  | nil => simp [commitmentCalls]
  | cons trace rest ih =>
    rw [commitmentCalls,List.length_cons,Nat.succ_mul,Nat.add_comm (_*k) k]
    exact Nat.add_le_add (replyCalls_le trace) (by split <;> omega)

/-- An earlier abort runs only the abort view. Otherwise the challenge
may be followed by a delivery or abort view. -/
def finalCalls (stopped endsChannel : Bool) : ℕ :=
  if stopped then 1 else 1 + endsChannel.toNat

def verifierCalls (P : BitProtocol) (n h : ℕ) : ℕ :=
  entries h * P.rounds n+2

theorem trialCalls_le {Reply : Type} (P : BitProtocol) (n h : ℕ)
    (traces : List (PublicTrace Reply (P.rounds n))) (stopped endsChannel : Bool)
    (scheduled : traces.length ≤ entries h) :
    commitmentCalls traces + finalCalls stopped endsChannel ≤ verifierCalls P n h := by
  have terminal : finalCalls stopped endsChannel ≤ 2 := by cases stopped <;> cases endsChannel <;> decide
  exact Nat.add_le_add ((commitmentCalls_le traces).trans (Nat.mul_le_mul_right _ scheduled)) terminal

open HonestArgumentCost (Polynomial)
open private OwfCommit.V19NPUniformCosts.poly_const OwfCommit.V19NPUniformCosts.poly_add
  OwfCommit.V19NPUniformCosts.poly_mul OwfCommit.V19NPUniformCosts.poly_pow
  OwfCommit.V19NPUniformCosts.poly_le from V19NPUniformCosts

local notation "const" => OwfCommit.V19NPUniformCosts.poly_const
local notation "add" => OwfCommit.V19NPUniformCosts.poly_add
local notation "mul" => OwfCommit.V19NPUniformCosts.poly_mul
local notation "pow" => OwfCommit.V19NPUniformCosts.poly_pow
local notation "minor" => OwfCommit.V19NPUniformCosts.poly_le

theorem verifierCalls_polynomial (P : BitProtocol) {h : ℕ → ℕ}
    (vertices : Polynomial h) (rounds : Polynomial P.rounds) :
    Polynomial (fun n => verifierCalls P n (h n)) := by
  have edges : Polynomial (fun n => entries (h n)) :=
    minor (pow vertices 2) (fun n => (ProtocolCost.edgeOrder_length (h n)).le.trans (ProtocolCost.card_edges_le _))
  exact add (mul edges rounds) (const 2)

theorem width_polynomial {slots cap : ℕ → ℕ} (s : Polynomial slots) (c : Polynomial cap) :
    Polynomial (fun n => width (slots n) (cap n)) := by
  apply add _ (mul s c)
  apply minor (add s (const 1))
  intro n
  exact Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide)).le

theorem verifierWidth_polynomial (A : Program) (P : BitProtocol) {h : ℕ → ℕ}
    (vertices : Polynomial h) (rounds : Polynomial P.rounds) :
    Polynomial (fun n => width (verifierCalls P n (h n)) (A.gates.fuel n)) :=
  width_polynomial (verifierCalls_polynomial P vertices rounds)
    ⟨A.gates.coefficient,A.gates.degree,fun _ => le_rfl⟩

end OwfCommit.V19AdaptivePathRegister
