import V19CHVReturnedOracle
import V19CHVNativeWitness
import V19CHVNativeFresh

/-! Decode the original source preimage on the checked native return. The
decoded test uses the target bucket and the seed from the same basis read. -/
namespace OwfCommit.V19CHVDecodedOracle

open ClassicalInteraction InteractiveHashing NativeSenderOpening ProverInstruments
open V19PublicKey V19OperationalPooledCHV NativeIHSource NativeSourceInversion
open V19HeavyParentInstrument V19CHVLastStep
open scoped Classical ENNReal
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option backward.isDefEq.lazyWhnfCore false

attribute [local irreducible] V19Grid.schedule

open private OwfCommit.V19OperationalPooledCHV.contextCut from V19OperationalPooledCHV
open private OwfCommit.V19CHVOutputOracle.Memory OwfCommit.V19CHVOutputOracle.readyAt from V19CHVOutputOracle
open private OwfCommit.V19CHVReturnedOracle.attach OwfCommit.V19CHVReturnedOracle.checkedAt
  from V19CHVReturnedOracle
open private OwfCommit.V19CHVJointOracle.labels_report OwfCommit.V19CHVJointOracle.labels_pure
  OwfCommit.V19CHVJointOracle.readyOperations from V19CHVJointOracle
open private OwfCommit.V19CHVSourceInput.reportMap from V19CHVSourceInput

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (context : PMF (Fin contexts))

local notation "Q" => X.recorder
local notation "N₀" => (Q).circuit
local notation "P₀" => (V19OperationalPooledCHV.program X c j context)
local notation "cut₀" => (OwfCommit.V19OperationalPooledCHV.contextCut (normal := normal) c j)
local notation "fit₀" => ((V19Grid.normal_iff I.wire f n).mp normal)
local notation "copy₀" => (V19MarkedDecomposition.componentCopies (V19Grid.schedule I.wire f) n c j)
local notation "fp" => (V19SourceExtraction.fingerprints (d n) b)
local notation "seeds₀" => (2 ^ V19SourceExtraction.fingerprintBits (d n) b)
local notation "S" => (V19SourceExtraction.schedule (d := d n) cut₀ context)
local notation "target₀" => (V19SourceExtraction.target cut₀ context (f n) fit₀ fp (Equiv.refl _))
local notation "Coord" => (V19CHVWireOracle.Coordinate N₀)

local instance : Nonempty (Fin (V19SourceExtraction.fingerprints (d n) b).experiment.seeds) :=
  ⟨⟨0,by change 0 < seeds₀; positivity⟩⟩

private abbrev TargetContext := (S).Context
private abbrev Pick := NativeIHSource.Choice (Q).T (V19ProtectedMiss.sitesAt I f n) (Q).padded

variable (v : TargetContext c j context) (pick : Pick X)
  (τ : PublicTranscript (V19SourceExtraction.pivots n (d n)) (V19Parameters.output n 0))
  (memory : OwfCommit.V19CHVOutputOracle.Memory X c)

local notation "Checked" => (V19CHVReturnedOracle.returnedProgram X c j context (v.1,pick) τ memory (target₀ v))
local notation "Ready" tag => (OwfCommit.V19CHVOutputOracle.readyAt X c j context (v.1,pick) τ memory tag (N₀).initial)

/-- The score supplied to the honest pair oracle is the native format's
actual test on the public target and observed fingerprint. -/
def nativeGood (θ : Fin contexts) (label : Bits (V19SourceExtraction.labelWidth n (d n)))
    (obs : NativeSourcePair.Observation seeds₀ (2^b)) : Bool :=
  decide ((P₀).format.Good label (θ,obs))

private theorem good_iff_positive (y : Bits (d n)) (g : Fin seeds₀) :
    (P₀).format.Good (target₀ v) (v.1,g,(fp).experiment.hash g ((fp).value y)) ↔
    (fp).positive ((S).heavy (f n) v.1) (fun z => (S).label v.1 v.2.1 z = v.2.2) y g := by
  change (V19SourceExtraction.format cut₀ context (f n) fit₀ fp (Equiv.refl _)).Good
    (target₀ v) (v.1,g,(fp).experiment.hash g ((fp).value y)) ↔ _
  unfold Format.Good Fingerprints.positive
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨z,mem,same⟩
    refine ⟨(fp).value z, ?_, same⟩
    rw [Fingerprints.mem_bucket, Equiv.symm_apply_apply]
    exact (V19SourceExtraction.compatible cut₀ context (f n) fit₀ fp (Equiv.refl _) v z).mp mem
  · rintro ⟨z,mem,same⟩
    refine ⟨(fp).value.symm z, ?_, ?_⟩
    · exact (V19SourceExtraction.compatible cut₀ context (f n) fit₀ fp (Equiv.refl _) v _).mpr
        ((Fingerprints.mem_bucket ..).mp mem)
    · change (fp).experiment.hash g ((fp).value ((fp).value.symm z)) = (fp).experiment.hash g ((fp).value y)
      simpa only [Equiv.apply_symm_apply] using same

/-- The source opening uses the actual stored preimage and the seed
obtained on the same verified return, including on rewound registers. -/
def decode (out : Option (Coord × Fin (Q).estimates × Fin seeds₀ × Fin (N₀).memory)) :
    Option (Bits n × Fin seeds₀) := out.map fun (tag,_,g,w) =>
  ((V19CHVNativeWitness.basisWitness X copy₀ tag.1 tag.2 pick.site w).val,g)

/-- The resulting quantum oracle has the original physical gates and adds
only a classical decoding of its returned basis report. -/
def program (q : Option Coord) : Program (Option (Bits n × Fin seeds₀)) (N₀).memory :=
  OwfCommit.V19CHVSourceInput.reportMap (Checked q) (decode X c j pick)

private def decodeAt (tag : Coord) (out : NativeSourcePair.Final (N₀).memory (Q).estimates seeds₀) :
    Option (Bits n × Fin seeds₀) :=
  out.map fun (_,g,w) => ((V19CHVNativeWitness.basisWitness X copy₀ tag.1 tag.2 pick.site w).val,g)

/-- The output law draws the completed row first, then reads and decodes
the checked terminal on the row's actual posterior. -/
theorem labels_complete (q : Coord) (σ : State (N₀).memory) :
    V19CHVJointOracle.labels (program X c j context v pick τ memory (some q)) σ =
      ((V19CHVWireOracle.completeProgram X c j v.1 pick q).run σ).bind (fun
        | (none,_) => PMF.pure none
        | (some tag,ρ) => (V19CHVJointOracle.labels
          (V19CHVSharedTerminal.readyChecked P₀ (v.1,pick) τ (Ready tag) (target₀ v)) ρ).map
            (decodeAt X c j pick tag)) := by
  rw [program, OwfCommit.V19CHVJointOracle.labels_report,V19CHVReturnedOracle.returnedProgram,
    V19CHVOutputOracle.completeWith_labels,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext out
  rcases out with ⟨_ | tag,ρ⟩
  · simp only [PMF.pure_map]; rfl
  · change (V19CHVJointOracle.labels (OwfCommit.V19CHVReturnedOracle.attach tag
      (OwfCommit.V19CHVReturnedOracle.checkedAt X c j context (v.1,pick) τ memory (target₀ v) tag)) ρ).map
      (decode X c j pick) = _
    rw [OwfCommit.V19CHVReturnedOracle.attach,OwfCommit.V19CHVJointOracle.labels_report,PMF.map_comp]
    have decode_eq : (decode X c j pick ∘ Option.map (fun last => (tag,last))) = decodeAt X c j pick tag := by
      funext out
      cases out <;> rfl
    exact congrArg (fun read => (V19CHVJointOracle.labels
      (V19CHVSharedTerminal.readyChecked P₀ (v.1,pick) τ (Ready tag) (target₀ v)) ρ).map read) decode_eq

/-- The decoded outcome is positive in the actual target bucket and
satisfies the target hash equation on its own original source image. -/
def success : Option (Bits n × Fin seeds₀) → Bool
  | none => false
  | some (x,g) => decide ((fp).positive ((S).heavy (f n) v.1)
      (fun z => (S).label v.1 v.2.1 z = v.2.2) (f n x) g ∧ (S).label v.1 v.2.1 (f n x) = v.2.2)

/-- Checked support certifies the target tag even before filtering on a
positive fingerprint. -/
theorem decoded_tag (q : Option Coord) (σ : State (N₀).memory) (tag : Coord)
    (e : Fin (Q).estimates) (g : Fin seeds₀) (w : Fin (N₀).memory)
    (seen : some (tag,e,g,w) ∈ (V19CHVJointOracle.labels (Checked q) σ).support) :
    (S).label v.1 v.2.1 (f n (V19CHVNativeWitness.basisWitness X copy₀ tag.1 tag.2 pick.site w).val) = v.2.2 := by
  obtain ⟨path,reported⟩ := V19CHVReturnedOracle.returned_path X c j context (v.1,pick) τ memory
    (target₀ v) q σ tag e g w seen
  exact V19CHVNativeWitness.returned_tag X c j context pick τ ⟨tag.1,tag.2,(N₀).initial,memory⟩
    v path e g w reported

/-- After forgetting the completed row and basis index, every possible
decoded preimage still verifies against the fixed source target. -/
theorem support_tag (q : Option Coord) (σ : State (N₀).memory) (x : Bits n) (g : Fin seeds₀)
    (seen : some (x,g) ∈ (V19CHVJointOracle.labels (program X c j context v pick τ memory q) σ).support) :
    (S).label v.1 v.2.1 (f n x) = v.2.2 := by
  rw [program, OwfCommit.V19CHVJointOracle.labels_report] at seen
  obtain ⟨output,raw,decoded⟩ := (PMF.mem_support_map_iff _ _ _).mp seen
  rcases output with _ | ⟨tag,e,seed,w⟩
  · simp [decode] at decoded
  · change some ((V19CHVNativeWitness.basisWitness X copy₀ tag.1 tag.2 pick.site w).val,seed) =
      some (x,g) at decoded
    have same := congrArg Prod.fst (Option.some.inj decoded)
    change (V19CHVNativeWitness.basisWitness X copy₀ tag.1 tag.2 pick.site w).val = x at same
    rw [← same]
    exact decoded_tag X c j context v pick τ memory q σ tag e seed w raw

/-- Every successful atom of the complete post-IH output is the product of
its preimage marginal and a uniform seed. Completion and abort retain
their original probability, independent of which seed is scored. -/
theorem fresh_atom (q : Option Coord) (σ : State (N₀).memory) (x : Bits n) (g : Fin seeds₀) :
    let μ := V19CHVJointOracle.labels (program X c j context v pick τ memory q) σ
    μ (some (x,g)) = PMF.uniformOfFintype (Fin seeds₀) g *
      (μ.map (Option.map Prod.fst)) (some x) := by
  dsimp only
  cases q with
  | none =>
    simp [program, OwfCommit.V19CHVJointOracle.labels_report,V19CHVReturnedOracle.returnedProgram,
      V19CHVOutputOracle.completeWith,OwfCommit.V19CHVJointOracle.labels_pure,decode,PMF.pure_map]
  | some q =>
    rw [labels_complete,PMF.map_bind,PMF.bind_apply,PMF.bind_apply,← ENNReal.tsum_mul_left]
    apply tsum_congr
    rintro ⟨out,ρ⟩
    cases out with
    | none => simp [PMF.pure_map]
    | some tag =>
      let μ := V19CHVJointOracle.labels
        (V19CHVSharedTerminal.readyChecked P₀ (v.1,pick) τ (Ready tag) (target₀ v)) ρ
      let basis (w : Fin (N₀).memory) :=
        (V19CHVNativeWitness.basisWitness X copy₀ tag.1 tag.2 pick.site w).val
      have uniform := V19CHVNativeFresh.ready_uniform P₀ (v.1,pick) τ (Ready tag) (target₀ v) ρ
      have atom := V19CHVNativeFresh.decoded_atom μ uniform basis x g
      change _ * (μ.map (decodeAt X c j pick tag)) (some (x,g)) =
        PMF.uniformOfFintype (Fin seeds₀) g * (_ * ((μ.map (decodeAt X c j pick tag)).map
          (Option.map Prod.fst)) (some x))
      have project : Option.map Prod.fst ∘ decodeAt X c j pick tag =
          Option.map (fun last => basis last.2.2) := by
        funext out
        cases out <;> rfl
      rw [PMF.map_comp,project,show (μ.map (decodeAt X c j pick tag)) (some (x,g)) = _ from atom,
        mul_left_comm]
      rfl

/-- The seed probability is the one from the installed native Toeplitz
fingerprint experiment. -/
theorem fresh (q : Option Coord) (σ : State (N₀).memory) (x : Bits n) (g : Fin seeds₀) :
    let μ := V19CHVJointOracle.labels (program X c j context v pick τ memory q) σ
    (μ (some (x,g))).toReal = (fp).experiment.seedMass g *
      ((μ.map (Option.map Prod.fst)) (some x)).toReal := by
  dsimp only
  rw [fresh_atom X c j context v pick τ memory q σ x g,ENNReal.toReal_mul]
  congr 1
  simp [PMF.uniformOfFintype_apply,V19SourceExtraction.fingerprints,one_div]

open private OwfCommit.V19HeavyWitnessInstrument.option_pmf_ext from V19HeavyWitnessInstrument
open private OwfCommit.V19SourceInstrument.map_apply_injective from V19SourceInstrument

/-- Equivalently, the original abort-preserving preimage law is followed
by appending an independent uniform fingerprint seed to each success. -/
theorem fresh_law (q : Option Coord) (σ : State (N₀).memory) :
    let μ := V19CHVJointOracle.labels (program X c j context v pick τ memory q) σ
    μ = (μ.map (Option.map Prod.fst)).bind V19CHVNativeFresh.attach := by
  dsimp only
  apply OwfCommit.V19HeavyWitnessInstrument.option_pmf_ext
  rintro ⟨x,g⟩
  rw [fresh_atom X c j context v pick τ memory q σ x g, PMF.bind_apply, tsum_eq_single (some x)]
  · rw [V19CHVNativeFresh.attach,OwfCommit.V19SourceInstrument.map_apply_injective _ _
      (fun a b eq => (Prod.mk.inj (Option.some.inj eq)).2),mul_comm]
  · intro y distinct
    rcases y with _ | y
    · simp [V19CHVNativeFresh.attach,PMF.pure_apply]
    · have different : y ≠ x := fun eq => distinct (congrArg some eq)
      simp [V19CHVNativeFresh.attach,PMF.map_apply,Ne.symm different]

/-- The observed fingerprint on a positive checked branch is exactly
the fingerprint of the decoded preimage's image. -/
theorem decoded_positive (tag : Coord) (e : Fin (Q).estimates) (g : Fin seeds₀)
    (w : Fin (N₀).memory)
    (accepted : V19CHVReturnedOracle.returnedTest X c j context (v.1,pick) τ memory
      (target₀ v) (nativeGood X c j context) (some (tag,e,g,w)) = true) :
    (fp).positive ((S).heavy (f n) v.1) (fun z => (S).label v.1 v.2.1 z = v.2.2)
      (f n (V19CHVNativeWitness.basisWitness X copy₀ tag.1 tag.2 pick.site w).val) g := by
  let R := OwfCommit.V19CHVJointOracle.readyOperations P₀ (v.1,pick) τ (Ready tag)
  change ((R.accepted w && decide (lookupIndex (P₀).index τ (R.index pick.site w) = target₀ v)) &&
    nativeGood X c j context v.1 (target₀ v) (g,R.fingerprint g (R.image pick.site w))) = true at accepted
  have good := of_decide_eq_true (Bool.and_eq_true_iff.mp accepted).2
  have image := V19CHVNativeWitness.image_eq X c j context v.1 pick τ
    ⟨tag.1,tag.2,(N₀).initial,memory⟩ w
  change R.image pick.site w = _ at image
  change (P₀).format.Good (target₀ v) (v.1,g,(fp).experiment.hash g ((fp).value (R.image pick.site w))) at good
  rw [image] at good
  exact (good_iff_positive X c j context v _ g).mp good

/-- On arbitrary post-IH input the actually decoded verified oracle
inherits the honest pair-event lower bound for this fixed target. -/
theorem success_le (q : Option Coord) (σ : State (N₀).memory) :
    mass (V19CHVJointOracle.labels (V19CHVOutputOracle.pairedProgram X c j context (v.1,pick) τ memory q) σ)
        (readyPairTest (P₀).index (target₀ v) (nativeGood X c j context)) ≤
      mass (V19CHVJointOracle.labels (program X c j context v pick τ memory q) σ)
        (success (f := f) c j context v) := by
  apply (V19CHVReturnedOracle.returned_le X c j context (v.1,pick) τ memory (target₀ v)
    (nativeGood X c j context) q σ).trans
  rw [program, OwfCommit.V19CHVJointOracle.labels_report]
  simp only [mass, PMF.map_comp]
  apply mass_mono
  intro output seen accepted
  cases output with
  | none => cases accepted
  | some output =>
    rcases output with ⟨tag,e,g,w⟩
    exact decide_eq_true ⟨decoded_positive X c j context v pick τ memory tag e g w accepted,
      decoded_tag X c j context v pick τ memory q σ tag e g w seen⟩

end
end OwfCommit.V19CHVDecodedOracle
