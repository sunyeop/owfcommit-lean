import OwfCommit.Model.PrefixExecution
import OwfCommit.Arguments.RelationExecution

/-! Measured classical-message executions of the graph verifier. The
    prover's output law is conditional on its entire surviving memory.
    Coherent access to its response circuits is a separate soundness input. -/
namespace OwfCommit.GraphInteraction

open HamiltonianProtocol ArgumentReduction RelationExecution PrefixExecution SequentialSoundness
open scoped ENNReal
noncomputable section

/-- A sender action yields a classical message and the corresponding updated
    private memory. An absent output is a public abort. The pinned public
    order identifies the edges already committed in this graph round. -/
structure Prover (σ : Type) (h : ℕ) where
  send : ℕ → Edge h → Commitments h → Transcript → σ → PMF (Option (Message × σ))
  answer : ℕ → Commitments h → Bool → σ → PMF (Option (Message × σ))

namespace Prover

variable {σ : Type} {h : ℕ} (A : Prover σ h) (P : BitProtocol) (n : ℕ)

def bitRounds (j : ℕ) (e : Edge h) (earlier : Commitments h)
    (r : Bits (P.receiverCoins n)) : ℕ → Transcript → σ → PMF (Option (Transcript × σ))
  | 0, t, s => PMF.pure (some (t,s))
  | k+1, t, s => (A.send j e earlier t s).bind fun
      | none => PMF.pure none
      | some (m,s') => bitRounds j e earlier r k (t ++ [(m,P.reply n r t m)]) s'

def commitEdges (j : ℕ) : List (Edge h) → Commitments h → σ → PMF (Option (Commitments h × σ))
  | [], t, s => PMF.pure (some (t,s))
  | e :: es, t, s => (PMF.uniformOfFintype (Bits (P.receiverCoins n))).bind fun r =>
    (A.bitRounds P n j e t r (P.rounds n) [] s).bind fun
      | none => PMF.pure none
      | some (u,s') => commitEdges j es (Function.update t e u) s'

def commit (j : ℕ) (s : σ) : PMF (Option (Commitments h × σ)) :=
  A.commitEdges P n j (edgeOrder h) (fun _ => []) s

/-- The checker is instantiated with the actual wire verifier at the
    protocol entry point. No fresh challenge is visible during commitment. -/
def openRound (check : Commitments h → Bool → Message → Bool) (j : ℕ) (b : Bool) :
    Option (Commitments h × σ) → PMF (Option σ)
  | none => PMF.pure none
  | some (t,s) => (A.answer j t b s).map fun
      | none => none
      | some (w,s') => if check t b w then some s' else none

def forced (check : Commitments h → Bool → Message → Bool)
    (j : ℕ) (s : σ) (b : Bool) : PMF (Option σ) :=
  (A.commit P n j s).bind (A.openRound check j b)

def round (check : Commitments h → Bool → Message → Bool) (j : ℕ) (s : σ) : PMF (Option σ) :=
  (A.commit P n j s).bind fun history =>
    (PMF.uniformOfFintype Bool).bind fun b => A.openRound check j b history

theorem round_eq_uniform_forced (check : Commitments h → Bool → Message → Bool)
    (j : ℕ) (s : σ) : A.round P n check j s =
      (PMF.uniformOfFintype Bool).bind (A.forced P n check j s) := by
  exact PMF.bind_comm _ _ _

def process (check : Commitments h → Bool → Message → Bool) (μ : PMF σ) : Process σ where
  initial := μ
  step := A.round P n check

end Prover

/-- A single program chooses its private-state type and conditional
    transitions across lengths. Its initialization receives the correlated
    state produced by the false-instance generator. -/
structure Machines (R : Relation) where
  Program : Type
  Memory : Program → ℕ → Type
  generate : Program → ℕ → PMF (FalseSample R)
  initialMemory : (A : Program) → (n : ℕ) → Message → GraphInstance → Workspace → PMF (Memory A n)
  prover : (A : Program) → BitProtocol → (n : ℕ) → Message → (G : GraphInstance) →
    Prover (Memory A n) G.vertices

abbrev WireChecker := (P : BitProtocol) → (n : ℕ) → (G : GraphInstance) →
  Commitments G.vertices → Bool → Message → Bool

namespace Machines

variable {K R} (M : Machines R) (D : WitnessPreservingReduction K R) (V : WireChecker)

def execution (A : M.Program) (P : BitProtocol) (n : ℕ) (x : Message) (G : GraphInstance)
    (w : Workspace) : Process (M.Memory A n) :=
  (M.prover A P n x G).process P n (V P n G) (M.initialMemory A n x G w)

def falseRuns : FalseRuns R where
  Program := M.Program
  generate := M.generate
  interact A P n x G w := (M.execution V A P n x G w).accepted (logSquaredRounds n)

def sampleRun (A : M.Program) (P : BitProtocol) (n : ℕ) (s : FalseSample R) : Process (M.Memory A n) :=
  M.execution V A P n s.statement (D.target n s.statement) s.prover

def prefixes (A : M.Program) (P : BitProtocol) (n : ℕ) : PrefixExperiment :=
  mixedPrefix (M.generate A n) (M.sampleRun D V A P n)

theorem repeated_law (A : M.Program) (P : BitProtocol) (n : ℕ) :
    (M.falseRuns V).experiment D P A n = ((M.prefixes D V A P n).trial (logSquaredRounds n - 1)).map
      (fun r => r.1 && r.2) := by
  have hk : logSquaredRounds n - 1 + 1 = logSquaredRounds n :=
    Nat.sub_add_cancel (le_max_left 1 _)
  exact ((mixed_after (M.generate A n) (M.sampleRun D V A P n) (logSquaredRounds n - 1)).trans
    (congrArg (fun k => (M.generate A n).bind fun s => (M.sampleRun D V A P n s).accepted k) hk)).symm

theorem selected_law (A : M.Program) (P : BitProtocol) (n : ℕ) :
    (M.prefixes D V A P n).selectedExperiment (logSquaredRounds n) =
      (M.generate A n).bind fun s => (M.sampleRun D V A P n s).selected (logSquaredRounds n) :=
  mixed_selected _ _ _

/-- Response to a prescribed challenge in the selected live round. -/
def selectedAgainst (A : M.Program) (P : BitProtocol) (n : ℕ) (b : Bool) : PMF Bool :=
  (M.generate A n).bind fun s =>
    let G := D.target n s.statement
    let prover := M.prover A P n s.statement G
    (M.sampleRun D V A P n s).selectedAgainst (fun j st c =>
      (prover.forced P n (V P n G) j st c).map Option.isSome) b (logSquaredRounds n)

theorem fair_selected_law (A : M.Program) (P : BitProtocol) (n : ℕ) :
    (PMF.uniformOfFintype Bool).bind (M.selectedAgainst D V A P n) =
      (M.prefixes D V A P n).selectedExperiment (logSquaredRounds n) := by
  rw [M.selected_law]
  unfold selectedAgainst
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool) (M.generate A n)]
  congr 1
  funext s
  apply Process.average_selectedAgainst
  intro j st
  rw [← PMF.map_bind]
  exact congrArg (PMF.map Option.isSome) ((M.prover A P n s.statement (D.target n s.statement)
    ).round_eq_uniform_forced P n _ j st).symm

theorem selectedAcceptance (A : M.Program) (P : BitProtocol) (n : ℕ) :
    (M.prefixes D V A P n).selectedAcceptance (logSquaredRounds n) =
      (((M.selectedAgainst D V A P n false) true).toReal +
       ((M.selectedAgainst D V A P n true) true).toReal) / 2 := by
  unfold PrefixExperiment.selectedAcceptance
  rw [← M.fair_selected_law, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
    ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  simp only [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, Fintype.card_bool]
  norm_num
  ring

end Machines
end
end OwfCommit.GraphInteraction
