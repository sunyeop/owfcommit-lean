import V19CampaignProofDraw

/-! Attach the completed triangular transcript to the same reached control. An abort invokes no additional sender operation. -/
namespace OwfCommit.V19CampaignProofTail

open ClassicalInteraction InteractiveHashing Matrix
open V19HeavyParentInstrument (Program)
open V19CHVIdealStrategy (Node branch normal switchAt branch_zero branch_succ)
open V19ResponderProofEmbed (route pull_route pull_constant)
open V19ResponderProofLocal (constant bind eval_bind eval_constant eval_map bounded_bind bounded_map bounded_constant)
open V19ResponderProofLink (Relation Live)
open V19FlowProofPlan (Plan Bounded eval)
open V19PropagateProof (pull pull_continueWith)
open scoped Classical
open V19PublicKey V19OperationalPooledCHV V19CHVPrefixExecution
open V19CHVQueryStrategy (Stop tail)
open V19CHVWireOracle (selectedOffset honest)
open V19CampaignProofNode (Row History)
open V19CampaignProofDraw (Mixtures Fair)
open V19ResponderProofLink (Final)
open V19PropagateProof (RowFamily runQueries rowsAtDepth)
open V19CHVQueryExecution (finish appendTail)
open V19ResponderProofLocal (map)
open private OwfCommit.V19CHVQueryStrategy.attachTail from V19CHVQueryStrategy
open private OwfCommit.V19CHVIdealStrategy.targetFor from V19CHVIdealStrategy
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option maxRecDepth 2400
set_option maxHeartbeats 1500000
attribute [local irreducible] V19Grid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal₀ : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal₀ sign accuracy b)
  (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))

local notation "C₀" => X.recorder.circuit
local notation "ok₀" => (V19Abort.rule I.wire f).valid n
local notation "m₀" => V19SourceExtraction.pivots n (d n)
local notation "w₀" => V19Parameters.output n 0
local notation "len₀" => V19SourceExtraction.labelWidth n (d n)
local notation "Q₀" => Coord X

variable (p : Pick X) (cut : Fin (V19SourceExtraction.pivots n (d n) + 1)) {D k : ℕ}
local notation "u₀" => cut.val
local notation "r₀" => (m₀-cut.val)
local notation "v₀" => (w₀+r₀)

abbrev Prefix := History Q₀ u₀ v₀
abbrev Suffix := History Q₀ r₀ w₀

abbrev Finishers (D k : ℕ) := Q₀ → Plan (Option (Suffix X cut)) D k

def append (h : PublicTranscript u₀ v₀) (z : Suffix X cut) : Tape n (d n) × Q₀ :=
  (OwfCommit.V19CHVQueryStrategy.attachTail cut h z.1,z.2)

def suffix (W : Finishers X cut D k) :
    Option (Prefix X cut) → Plan (Option (Tape n (d n) × Q₀)) D k
  | none => constant none
  | some (h,q) => V19ResponderProofLocal.map (W q) (Option.map (append X cut h))

variable {R : Relation X.recorder.circuit.memory D} {tick : ℕ}

theorem suffix_live (W : Finishers X cut D k)
    (law : ∀ q, Live R R id (W q) tick (honest C₀ ok₀ (selectedOffset X c j p) r₀ w₀ u₀ q))
    (a : Prefix X cut) :
    Live R R id (suffix X cut W (some a)) tick (tail X c j p (some ⟨cut,a⟩)) := by
  obtain ⟨h,q⟩ := a
  intro A B az bz rel
  rw [tail,finish,pull_continueWith,suffix,eval_map]
  apply law q
  · exact (pull_constant _ _).trans az
  · exact bz
  · rintro ⟨τ,u⟩
    simp only [Option.elim_some,pull_constant]
    exact rel (append X cut h (τ,u))

theorem suffix_size (W : Finishers X cut D k)
    (fit : ∀ q, Bounded (W q) tick) (a : Option (Prefix X cut)) :
    Bounded (suffix X cut W a) tick := by
  rcases a with _|⟨h,q⟩
  · exact bounded_constant _ _
  · exact fit q

end

end OwfCommit.V19CampaignProofTail
