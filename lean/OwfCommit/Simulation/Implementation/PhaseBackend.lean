import OwfCommit.Simulation.Implementation.PhaseReflection
import OwfCommit.Simulation.Implementation.PhaseLayout

/-! A simulator backend that synthesizes both phase words. The forward
program is independently compiled on the padded record coordinates. -/
namespace OwfCommit.SZKPhaseBackend

open ClassicalInteraction Matrix VerifiedSimulation GuessCircuitCost SimulatorCost HamiltonianProtocol
open SZKPhaseGates SZKPhaseLayout SZKPhaseReflection
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

section Instrument

variable (G : GateSet) {d : ℕ} (I : Instrument Bool d)

def matchCode : List (Step (gateSet G) (d * (padded I).workspace)) :=
  compile G d (mark (matchWire I))

def blankCode : List (Step (gateSet G) (d * (padded I).workspace)) :=
  compile G d (blank (tail I))

@[simp] theorem matchCode_length : (matchCode G I).length = 1 := by
  rw [matchCode, compile_length, mark_length]

theorem blankCode_length : (blankCode G I).length ≤ 6 * (width I)^4 := by
  rw [blankCode, compile_length]
  exact blank_length _

theorem matchCode_denotes : run (matchCode G I) = (padded I).matchAction := by
  rw [matchCode, run_compile]
  ext row col : 1
  obtain ⟨x,rfl⟩ := (coordinate d (width I)).surjective row
  obtain ⟨y,rfl⟩ := (coordinate d (width I)).surjective col
  rw [show coordinate d (width I) = SZKPhaseColumns.coordinate d (width I) from rfl,
    SZKPhaseColumns.wired_entry]
  change _ = (padded I).matchAction (coordinate d (width I) x) (coordinate d (width I) y)
  rw [matchAction_coordinate]
  by_cases h : x = y
  · subst x
    simp [mark_correct]
  · simp [mark_correct, h]

theorem blankCode_denotes : run (blankCode G I) = (padded I).blankAction := by
  rw [blankCode, run_compile]
  ext row col : 1
  obtain ⟨x,rfl⟩ := (coordinate d (width I)).surjective row
  obtain ⟨y,rfl⟩ := (coordinate d (width I)).surjective col
  rw [show coordinate d (width I) = SZKPhaseColumns.coordinate d (width I) from rfl,
    SZKPhaseColumns.wired_entry]
  change _ = (padded I).blankAction (coordinate d (width I) x) (coordinate d (width I) y)
  rw [blankAction_coordinate]
  by_cases h : x = y
  · subst x
    simp [blank_correct]
  · simp [blank_correct, h]

end Instrument

/-- An exact initialized-column certificate for a forward gate word. -/
def ForwardInitialized {G : GateSet} {d : ℕ} (I : Instrument Bool d) {O : Type}
    (code : O → List (Step G (d * (padded I).workspace))) (l : List O) : Prop :=
  let F : Operator (d * (padded I).workspace) := interpret (fun op => run (code op)) l
  F * (padded I).zeroInput = (show RewindCircuit.Rect d (d * (padded I).workspace) from embed I)

section Native

variable {A : NativePrograms} {G : GateSet} {P : BitProtocol}

def tape (V : A.Verifier) (J : Round) : Instrument Bool J.d :=
  SZKSimulatorDilation.tapeInstrument (P := P) V J

attribute [local irreducible] tape

/-- The independent costs and initialized law of the forward compiler.
Its gate words use the padded coordinates, with a dedicated match bit. -/
structure Forward (A : NativePrograms) (G : GateSet) (P : BitProtocol) where
  protocol : ProtocolPolynomial P
  allocation : ∀ (_ : A.Verifier) (J : Round), ForwardOp P J.n J.h → ℕ
  allocation_bound : ∀ V, ∃ c k : ℕ, ∀ J op, allocation V J op ≤ c * J.size ^ k
  width_bound : ∀ V J, width (tape (P := P) V J) ≤ resourceSize P J (allocation V J)
  code : ∀ (V : A.Verifier) (J : Round), ForwardOp P J.n J.h →
    List (Step G (J.d * (padded (tape (P := P) V J)).workspace))
  initialized : ∀ (V : A.Verifier) (J : Round),
    ForwardInitialized (tape (P := P) V J) (code V J) (forward P J.n J.h)
  generate : ∀ (_ : A.Verifier) (J : Round), ForwardOp P J.n J.h → ℕ
  forward_bound : ∀ V, ∃ c k : ℕ, ∀ J op,
    (code V J op).length + generate V J op ≤ c * resourceSize P J (allocation V J) ^ k
  other : A.Verifier → Round → ℕ
  other_bound : ∀ V, ∃ c k : ℕ, ∀ J, other V J ≤ c * resourceSize P J (allocation V J) ^ k

namespace Forward

variable (S : Forward A G P)

def words (V : A.Verifier) (J : Round) (op : ForwardOp P J.n J.h) :
    List (Step (gateSet G) (J.d * (padded (tape (P := P) V J)).workspace)) :=
  (S.code V J op).map otherStep

def gates (V : A.Verifier) (J : Round) : Primitive P J (padded (tape (P := P) V J)).workspace →
    List (Step (gateSet G) (J.d * (padded (tape (P := P) V J)).workspace)) :=
  let I := tape (P := P) V J
  SZKSimulatorBackend.primitiveWord (padded I) (S.words V J) (matchCode G I) (blankCode G I)

/-- Charge one generation unit for each emitted addressed phase instruction. -/
def generation (V : A.Verifier) (J : Round) (op : Primitive P J (padded (tape (P := P) V J)).workspace) : ℕ :=
  match op with
  | .inl i => S.generate V J i
  | .inr _ => (S.gates V J op).length

private theorem phase_budget (V : A.Verifier) (J : Round)
    (op : PhaseOp (Nat.clog 2 (padded (tape (P := P) V J)).workspace)) :
    (S.gates V J (.inr op)).length + S.generation V J (.inr op) ≤
      12 * resourceSize P J (S.allocation V J)^4 := by
  have h := (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (S.width_bound V J) 4))
  have blank := (blankCode_length G (tape (P := P) V J)).trans h
  cases op with
  | phaseMatch =>
    change (matchCode G _).length + (matchCode G _).length ≤ _
    simp only [matchCode_length]
    have pos : 0 < resourceSize P J (S.allocation V J) :=
      Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (S.width_bound V J)
    have pp : 0 < resourceSize P J (S.allocation V J)^4 := Nat.pow_pos pos
    omega
  | phaseBlank =>
    change (blankCode G _).length + (blankCode G _).length ≤ _
    omega
  | testBlank => exact Nat.zero_le _

theorem primitive_budget (V : A.Verifier) : ∃ c k : ℕ, ∀ J op,
    (S.gates V J op).length + S.generation V J op ≤ c * resourceSize P J (S.allocation V J) ^ k := by
  obtain ⟨c,k,fwd⟩ := S.forward_bound V
  refine ⟨c+12, max k 4, fun J op => ?_⟩
  let R := resourceSize P J (S.allocation V J)
  have pos : 1 ≤ R := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (S.width_bound V J)
  change _ ≤ (c+12) * R ^ max k 4
  cases op with
  | inl i =>
    simpa only [gates, SZKSimulatorBackend.primitiveWord, generation, words, List.length_map] using
      (fwd J i).trans (Nat.mul_le_mul (by omega : c ≤ c+12) (Nat.pow_le_pow_right pos (le_max_left k 4)))
  | inr i =>
    exact (S.phase_budget V J i).trans (Nat.mul_le_mul (by omega : 12 ≤ c+12)
      (Nat.pow_le_pow_right pos (le_max_right k 4)))

private theorem forward_word (V : A.Verifier) (J : Round) (l : List (ForwardOp P J.n J.h)) :
    interpret (run ∘ S.gates V J) (l.map Sum.inl) = interpret (fun i => run (S.code V J i)) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change interpret (run ∘ S.gates V J) (l.map Sum.inl) * run (S.words V J i) = _
    rw [ih, words, run_other]
    rfl

/-- The actual simulator Backend with internally synthesized match and
blank phases and the original tape-driven native output. -/
def backend : Backend A (gateSet G) P where
  protocol := S.protocol
  allocation := S.allocation
  allocation_bound := S.allocation_bound
  layout V J := padded (tape (P := P) V J)
  workspace_bound V J := (clog_workspace_le _).trans (S.width_bound V J)
  gates := S.gates
  action V J := run ∘ S.gates V J
  denotes _ _ _ := rfl
  generate := S.generation
  primitive_bound := S.primitive_budget
  other := S.other
  other_bound := S.other_bound
  matched_semantics V J r ρ := by
    rw [S.forward_word V J]
    dsimp only
    have ready := S.initialized V J
    unfold ForwardInitialized at ready
    dsimp only at ready
    rw [ready, SZKPhaseLayout.readMatch_embed, tape]
    exact congrArg jointToOperator
      (SimulatorTapeRealization.branch ((A.round V P J.n J.h J.graph J.d J.i).replies J.graph) J.graph true ρ)
  match_semantics V J :=
    SZKSimulatorBackend.phase_match (padded (tape (P := P) V J)) (S.words V J) _ _
      (matchCode_denotes G (tape (P := P) V J))
  zero_semantics V J :=
    SZKSimulatorBackend.phase_blank (padded (tape (P := P) V J)) (S.words V J) _ _
      (blankCode_denotes G (tape (P := P) V J))

end Forward
end Native
end
end OwfCommit.SZKPhaseBackend
