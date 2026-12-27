import OwfCommit.Extraction.CHV.RetainedCall
import OwfCommit.Extraction.CHV.SourceControl

/-! Construct the opening branches and their product data by appending
fresh seeds to the actual live prefix and to the actual continuation.
The first observed record can control the second program and its input. -/
namespace OwfCommit.CHVSeededCall

open TerminalWitness NativeSourceInversion NativeIHSource InteractiveHashing ThresholdParameters
open CHVFreshWitness CHVRetainedCall PhysicalCHVPreparation
open TreeSourceExtraction (pivots)
open scoped Classical BigOperators
noncomputable section
set_option quotPrecheck false

variable {n d contexts range : ℕ} (cut : Fin contexts → Fin n) (law : PMF (Fin contexts))
  (f : Bits n → Bits d) (normal : output n 0 < n) (F : Fingerprints d range)
local notation "G" => Fin F.experiment.seeds
local notation "Idx" => Fin (2^output n 0)
local notation "Obs" => Fin (F.experiment.seeds*range)
local notation "schedule₀" => TreeSourceExtraction.schedule (d := d) cut law
local notation "format₀" => TreeSourceExtraction.format cut law f normal F (Equiv.refl G)
local notation "seed" => seedVector F.experiment.seedMass

private theorem seed_normalized : ∑ g, ‖seed g‖^2 = 1 := by
  simpa only [seedVector_mass _ F.experiment.nonneg] using F.experiment.normalized

/-- The endpoint labels and checked witness are fixed before the current
fingerprint seed enters that endpoint. The second continuation accepts
the entire measured first register and its observed record. -/
structure Branch (v : (schedule₀).Context) where
  inputs : ℕ
  outputs : ℕ
  witnesses : ℕ
  transcript : PublicTranscript (pivots n d) (output n 0)
  decode : Fin witnesses → Bits n × (format₀).Seed v.1
  first : Fin inputs → Opening Idx (Fin witnesses)
  last : Fin outputs → Opening Idx (Fin witnesses)
  resume : Record Idx Obs → State (Fin (inputs*F.experiment.seeds)) →ₗᵢ[ℂ] State (Fin outputs)
  firstValid : ∀ i, (first i).valid = true →
    SourceTerminal.wireValid cut law f normal F (Equiv.refl G) v transcript (first i).index
      (decode (first i).witness).1 (decode (first i).witness).2
  lastValid : ∀ i, (last i).valid = true →
    SourceTerminal.wireValid cut law f normal F (Equiv.refl G) v transcript (last i).index
      (decode (last i).witness).1 (decode (last i).witness).2

variable {cut law f normal F}
variable {v : (TreeSourceExtraction.schedule (d := d) cut law).Context}

private def decideWire (transcript : PublicTranscript (pivots n d) (output n 0))
    (index : Idx) (x : Bits n) (s : (format₀).Seed v.1) :
    Decidable (SourceTerminal.wireValid cut law f normal F (Equiv.refl G) v transcript index x s) := by
  unfold SourceTerminal.wireValid
  exact Bool.decEq _ _

/-- Validate the reported opening against the public transcript and the
actual decoded source witness before appending the fingerprint seed. -/
def checkedOpening {witnesses : ℕ} (transcript : PublicTranscript (pivots n d) (output n 0))
    (decode : Fin witnesses → Bits n × (format₀).Seed v.1) (reported : Opening Idx (Fin witnesses)) :
    Opening Idx (Fin witnesses) :=
  {reported with valid := reported.valid &&
    (@decide _ (decideWire transcript reported.index (decode reported.witness).1 (decode reported.witness).2))}

theorem checkedOpening_valid {witnesses : ℕ} (transcript : PublicTranscript (pivots n d) (output n 0))
    (decode : Fin witnesses → Bits n × (format₀).Seed v.1) (reported : Opening Idx (Fin witnesses)) :
    (checkedOpening transcript decode reported).valid = true ↔ reported.valid = true ∧
      SourceTerminal.wireValid cut law f normal F (Equiv.refl G) v transcript reported.index
        (decode reported.witness).1 (decode reported.witness).2 := by
  simp only [checkedOpening,Bool.and_eq_true,decide_eq_true_eq]

/-- Construct both verified endpoints from seed-free opening descriptors.
The continuation still receives the original first record and state. -/
def Branch.ofWireCheck {inputs outputs witnesses : ℕ}
    (transcript : PublicTranscript (pivots n d) (output n 0))
    (decode : Fin witnesses → Bits n × (format₀).Seed v.1)
    (first : Fin inputs → Opening Idx (Fin witnesses))
    (last : Fin outputs → Opening Idx (Fin witnesses))
    (resume : Record Idx Obs → State (Fin (inputs*F.experiment.seeds)) →ₗᵢ[ℂ] State (Fin outputs)) :
    Branch cut law f normal F v where
  inputs := inputs
  outputs := outputs
  witnesses := witnesses
  transcript := transcript
  decode := decode
  first i := checkedOpening transcript decode (first i)
  last o := checkedOpening transcript decode (last o)
  resume := resume
  firstValid i valid := ((checkedOpening_valid transcript decode (first i)).mp valid).2
  lastValid o valid := ((checkedOpening_valid transcript decode (last o)).mp valid).2

private def tag {Z : Type} {m : ℕ} (open₀ : Opening Z (Fin m)) (g : G) :
    Opening Z (Fin (m*F.experiment.seeds)) :=
  ⟨open₀.valid,open₀.index,finProdFinEquiv (open₀.witness,g)⟩

/-- Both endpoint basis decoders retain the actual fingerprint seed. Only
the second endpoint executes its appended seed after the continuation. -/
def Branch.wire (B : Branch cut law f normal F v) : WireBranch cut law f normal F (Equiv.refl G) v where
  inputs := B.inputs*F.experiment.seeds
  outputs := B.outputs*F.experiment.seeds
  witnesses := B.witnesses*F.experiment.seeds
  transcript := B.transcript
  decode w := let u := finProdFinEquiv.symm w; ((B.decode u.1).1,u.2,(B.decode u.1).2)
  first i := let u := finProdFinEquiv.symm i; tag (B.first u.1) u.2
  last o := let u := finProdFinEquiv.symm o; tag (B.last u.1) u.2
  resume rec := (appendSeed finProdFinEquiv seed (seed_normalized F)).comp (B.resume rec)
  firstValid i valid := by
    simpa only [tag,Equiv.symm_apply_apply] using B.firstValid (finProdFinEquiv.symm i).1 valid
  lastValid o valid := by
    simpa only [tag,Equiv.symm_apply_apply] using B.lastValid (finProdFinEquiv.symm o).1 valid

namespace Branch

variable (B : Branch cut law f normal F v)

@[simp] theorem first_seed (i : Fin B.inputs) (g : G) : B.wire.first (finProdFinEquiv (i,g)) = tag (B.first i) g := by
  change tag (B.first (finProdFinEquiv.symm (finProdFinEquiv (i,g))).1)
    (finProdFinEquiv.symm (finProdFinEquiv (i,g))).2 = _
  rw [Equiv.symm_apply_apply]

@[simp] theorem last_seed (o : Fin B.outputs) (g : G) : B.wire.last (finProdFinEquiv (o,g)) = tag (B.last o) g := by
  change tag (B.last (finProdFinEquiv.symm (finProdFinEquiv (o,g))).1)
    (finProdFinEquiv.symm (finProdFinEquiv (o,g))).2 = _
  rw [Equiv.symm_apply_apply]

@[simp] theorem decode_seed (w : Fin B.witnesses) (g : G) :
    B.wire.decode (finProdFinEquiv (w,g)) = ((B.decode w).1,g,(B.decode w).2) := by
  unfold wire
  simp only [Equiv.symm_apply_apply]

end Branch

section Live

variable {count : ℕ} (branches : Fin count → Branch cut law f normal F v) (aborts : ℕ)

abbrev Unseeded := Fin aborts ⊕ (Σ j : Fin count, Fin (branches j).inputs)
abbrev Seeded := WireInput (fun j => (branches j).wire) (Fin aborts)

private def unseededPiece (ψ : State (Unseeded branches aborts)) (j : Fin count) :
    State (Fin (branches j).inputs) := WithLp.toLp 2 fun i => ψ (.inr ⟨j,i⟩)

private def appendLinear : State (Unseeded branches aborts) →ₗ[ℂ] State (Seeded branches aborts) where
  toFun ψ := WithLp.toLp 2 fun
    | .inl a => ψ (.inl a)
    | .inr ⟨j,i⟩ => appendSeed finProdFinEquiv seed (seed_normalized F) (unseededPiece branches aborts ψ j) i
  map_add' ψ φ := by
    ext u
    rcases u with a | ⟨j,i⟩
    · rfl
    · change appendSeed finProdFinEquiv seed (seed_normalized F) (unseededPiece branches aborts (ψ+φ) j) i = _
      rw [show unseededPiece branches aborts (ψ+φ) j =
        unseededPiece branches aborts ψ j + unseededPiece branches aborts φ j from rfl,map_add]
      rfl
  map_smul' c ψ := by
    ext u
    rcases u with a | ⟨j,i⟩
    · rfl
    · change appendSeed finProdFinEquiv seed (seed_normalized F) (unseededPiece branches aborts (c • ψ) j) i = _
      rw [show unseededPiece branches aborts (c • ψ) j = c • unseededPiece branches aborts ψ j from rfl,map_smul]
      rfl

private theorem append_norm_sq (ψ : State (Unseeded branches aborts)) :
    ‖appendLinear branches aborts ψ‖^2 = ‖ψ‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq,Fintype.sum_sum_type,Fintype.sum_sigma]
  apply congrArg₂ (·+·) rfl
  refine Finset.sum_congr rfl fun j _ => ?_
  change (∑ i, ‖appendSeed finProdFinEquiv seed (seed_normalized F) (unseededPiece branches aborts ψ j) i‖^2) =
    ∑ i, ‖unseededPiece branches aborts ψ j i‖^2
  rw [← EuclideanSpace.norm_sq_eq,← EuclideanSpace.norm_sq_eq,LinearIsometry.norm_map]

/-- Attach a fresh seed on every live history without measuring the
prefix or modifying its abort register. -/
def appendLive : State (Unseeded branches aborts) →ₗᵢ[ℂ] State (Seeded branches aborts) where
  toLinearMap := appendLinear branches aborts
  norm_map' ψ := by
    nlinarith only [append_norm_sq branches aborts ψ,norm_nonneg (appendLinear branches aborts ψ),norm_nonneg ψ]

theorem append_abort (ψ : State (Unseeded branches aborts)) (a : Fin aborts) :
    appendLive branches aborts ψ (.inl a) = ψ (.inl a) := rfl

theorem append_live (ψ : State (Unseeded branches aborts)) (j : Fin count) (i : Fin (branches j).inputs) (g : G) :
    appendLive branches aborts ψ (.inr ⟨j,finProdFinEquiv (i,g)⟩) = ψ (.inr ⟨j,i⟩) * seed g :=
  appendSeed_apply finProdFinEquiv seed (seed_normalized F) (unseededPiece branches aborts ψ j) i g

private theorem conditional_append (ψ : State (Unseeded branches aborts)) (j : Fin count) :
    conditional (fun k => wireCode (branches k).wire) (appendLive branches aborts ψ) j =
      appendSeed finProdFinEquiv seed (seed_normalized F)
        (((‖unseededPiece branches aborts ψ j‖ : ℂ)⁻¹) • unseededPiece branches aborts ψ j) := by
  change (((‖appendSeed finProdFinEquiv seed (seed_normalized F)
    (unseededPiece branches aborts ψ j)‖ : ℂ)⁻¹) •
      appendSeed finProdFinEquiv seed (seed_normalized F) (unseededPiece branches aborts ψ j)) = _
  rw [LinearIsometry.norm_map,map_smul]

end Live

section Call

variable {A : Type} [Fintype A]

/-- One unseeded physical prefix, with its entire abort environment and
one wire-checked pair of endpoint programs per live history. -/
structure Code (A : Type) [Fintype A] where
  histories : ℕ
  aborts : ℕ
  branches : Fin histories → Branch cut law f normal F v
  evolve : State A →ₗᵢ[ℂ] State (Unseeded branches aborts)

variable (K : Code (cut := cut) (law := law) (f := f) (normal := normal) (F := F) (v := v) A)

def Code.call : Call cut law f normal F v A where
  histories := K.histories
  aborts := K.aborts
  wire j := (K.branches j).wire
  evolve := (appendLive K.branches K.aborts).comp K.evolve

set_option maxHeartbeats 1000000 in
/-- The actual `Call` gets its `Products` from the two seed insertions.
No endpoint probability or conditional prepared-state law is supplied. -/
def Code.products (input : State A) (unit : ‖input‖ = 1) : Products K.call input unit := by
  intro j
  let B := K.branches j
  let ψ := K.evolve input
  let x := unseededPiece K.branches K.aborts ψ j
  let b := (data K.call input unit).terminal.branch j
  let decode := (data K.call input unit).decode j
  let label := (wireCode B.wire).experiment.label
  let target := (wireCode B.wire).target
  refine ProductRead.ofAppended b decode seed (seed_normalized F)
    finProdFinEquiv finProdFinEquiv (((‖x‖ : ℂ)⁻¹) • x) B.resume
    (fun i => (B.first i).valid = true ∧ label (B.first i).index = target)
    (fun o => (B.last o).valid = true ∧ label (B.last o).index = target)
    (fun i => (B.decode (B.first i).witness).1) (fun o => (B.decode (B.last o).witness).1)
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro i g
    change (B.wire.first (finProdFinEquiv (i,g))).valid = true ∧
      label (B.wire.first (finProdFinEquiv (i,g))).index = target ↔ _
    rw [B.first_seed]
    rfl
  · intro o g
    change (B.wire.last (finProdFinEquiv (o,g))).valid = true ∧
      label (B.wire.last (finProdFinEquiv (o,g))).index = target ↔ _
    rw [B.last_seed]
    rfl
  · intro i g
    let w := (B.wire.first (finProdFinEquiv (i,g))).witness
    change ((B.wire.decode w).1,(B.wire.decode w).2.1) = _
    dsimp only [w]
    rw [B.first_seed]
    change ((B.wire.decode (finProdFinEquiv ((B.first i).witness,g))).1,
      (B.wire.decode (finProdFinEquiv ((B.first i).witness,g))).2.1) = _
    rw [B.decode_seed]
  · intro o g
    let w := (B.wire.last (finProdFinEquiv (o,g))).witness
    change ((B.wire.decode w).1,(B.wire.decode w).2.1) = _
    dsimp only [w]
    rw [B.last_seed]
    change ((B.wire.decode (finProdFinEquiv ((B.last o).witness,g))).1,
      (B.wire.decode (finProdFinEquiv ((B.last o).witness,g))).2.1) = _
    rw [B.decode_seed]
  · exact conditional_append K.branches K.aborts ψ j
  · intro rec
    rfl

end Call

section Routed

open CHVSourceControl

variable {Y : Type} {m r : ℕ} (P : HeavyParentInstrument.Program Y m) (live : Option Y → Bool)

/-- The native source control routes the unseeded opening histories.
Fine Kraus and reference coordinates remain in this same routing. -/
structure RoutedCode where
  histories : ℕ
  aborts : ℕ
  branches : Fin histories → Branch cut law f normal F v
  size : Option Y → ℕ
  localGate : ∀ tag, State (Fin m) →ₗᵢ[ℂ] State (Fin (size tag))
  layout : CHVSourceControl.Output (B := fun tag => Fin (size tag)) P r ≃ Unseeded branches aborts
  stopped : ∀ u b, live (report P r u) = false → (layout ⟨u,b⟩).isLeft = true

variable {P live} (K : RoutedCode (cut := cut) (law := law) (f := f) (normal := normal) (F := F)
  (v := v) (r := r) P live)

/-- Route the actual source output, then append the first seed on each
live rail. The stopped rails stay in the original abort space. -/
def RoutedCode.seeded : Code (cut := cut) (law := law) (f := f) (normal := normal) (F := F) (v := v) (NativeInput P r) where
  histories := K.histories
  aborts := K.aborts
  branches := K.branches
  evolve := intoLayout P r K.localGate K.layout

theorem RoutedCode.live_report (i : Σ j, Fin (K.branches j).inputs) :
    live (report P r (K.layout.symm (.inr i)).1) = true := by
  cases seen : live (report P r (K.layout.symm (.inr i)).1) with
  | false =>
    have stopped := K.stopped (K.layout.symm (.inr i)).1 (K.layout.symm (.inr i)).2 seen
    rw [Sigma.eta,Equiv.apply_symm_apply] at stopped
    exact stopped
  | true => rfl

theorem RoutedCode.abort_coordinate (ψ : State (NativeInput P r)) (u : Hidden P r)
    (b : Fin (K.size (report P r u))) (a : Fin K.aborts) (route : K.layout ⟨u,b⟩ = .inl a) :
    K.seeded.call.evolve ψ (.inl a) =
      K.localGate (report P r u) (WithLp.toLp 2 fun s => ψ (coordinates P r (u,s))) b := by
  change appendLive K.branches K.aborts (intoLayout P r K.localGate K.layout ψ) (.inl a) = _
  rw [append_abort,← route]
  exact intoLayout_coordinate P r K.localGate K.layout ψ u b

theorem RoutedCode.live_coordinate (ψ : State (NativeInput P r)) (u : Hidden P r)
    (b : Fin (K.size (report P r u))) (j : Fin K.histories) (i : Fin (K.branches j).inputs)
    (g : G) (route : K.layout ⟨u,b⟩ = .inr ⟨j,i⟩) :
    K.seeded.call.evolve ψ (.inr ⟨j,finProdFinEquiv (i,g)⟩) =
      K.localGate (report P r u) (WithLp.toLp 2 fun s => ψ (coordinates P r (u,s))) b * seed g := by
  change appendLive K.branches K.aborts (intoLayout P r K.localGate K.layout ψ)
    (.inr ⟨j,finProdFinEquiv (i,g)⟩) = _
  rw [append_live,← route,intoLayout_coordinate]

end Routed
end
end OwfCommit.CHVSeededCall
