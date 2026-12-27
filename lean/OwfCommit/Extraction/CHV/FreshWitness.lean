import OwfCommit.Extraction.SourceTerminal

/-! Both terminal endpoints append a seed register. The first observation
may control the entire continuation. Only the fresh seed of the endpoint
whose witness is returned must factor out of its decoded mass. -/
namespace OwfCommit.CHVFreshWitness

open NativeSourceInversion TerminalWitness TreeSourceExtraction
open scoped Classical BigOperators
noncomputable section

open private OwfCommit.NativeSourceInversion.eventMass_by_output OwfCommit.NativeSourceInversion.lastMatch
  from OwfCommit.Extraction.NativeSourceInversion

section Seed

variable {I O G : Type} [Fintype I] [Fintype O] [Fintype G] (coordinates : I × G ≃ O)

/-- Tensor by a fixed normalized seed vector, using the physical indexing
of the extended register. -/
def appendSeed (seed : G → ℂ) (normalized : ∑ g, ‖seed g‖^2 = 1) : State I →ₗᵢ[ℂ] State O where
  toLinearMap := {
    toFun ψ := WithLp.toLp 2 (fun o => ψ (coordinates.symm o).1 * seed (coordinates.symm o).2)
    map_add' ψ φ := by ext o; exact add_mul _ _ _
    map_smul' c ψ := by ext o; exact mul_assoc _ _ _ }
  norm_map' ψ := by
    let u : State O := WithLp.toLp 2 (fun o => ψ (coordinates.symm o).1 * seed (coordinates.symm o).2)
    have eq : ‖u‖^2 = ‖ψ‖^2 := by
      rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,← coordinates.sum_comp,Fintype.sum_prod_type]
      have entry (i : I) (g : G) : u (coordinates (i,g)) = ψ i * seed g := by
        change ψ (coordinates.symm (coordinates (i,g))).1 * seed (coordinates.symm (coordinates (i,g))).2 = _
        rw [Equiv.symm_apply_apply]
      simp only [entry,norm_mul,mul_pow,← Finset.mul_sum,normalized,mul_one]
    change ‖u‖ = ‖ψ‖
    nlinarith only [eq,norm_nonneg u,norm_nonneg ψ]

@[simp] theorem appendSeed_apply (seed : G → ℂ) (normalized) (ψ : State I) (i : I) (g : G) :
    appendSeed coordinates seed normalized ψ (coordinates (i,g)) = ψ i * seed g := by
  change ψ (coordinates.symm (coordinates (i,g))).1 * seed (coordinates.symm (coordinates (i,g))).2 = _
  rw [Equiv.symm_apply_apply]

/-- The fingerprint distribution is prepared coherently with nonnegative
square-root amplitudes. -/
def seedVector (mass : G → ℝ) (g : G) : ℂ := Real.sqrt (mass g)

omit [Fintype G] in
@[simp] theorem seedVector_mass (mass : G → ℝ) (nonneg : ∀ g, 0 ≤ mass g) (g : G) :
    ‖seedVector mass g‖^2 = mass g := by
  rw [seedVector,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (nonneg g)]

end Seed

section Terminal

variable {X G : Type} [Fintype G] (b : SourceTerminalBranch)
  (decode : Fin b.witnesses → X × G)

private abbrev firstOk (i : Fin b.inputs) :=
  (b.experiment.first i).valid = true ∧ b.experiment.label (b.experiment.first i).index = b.target

private abbrev lastOk (o : Fin b.outputs) :=
  (b.experiment.last o).valid = true ∧ b.experiment.label (b.experiment.last o).index = b.target

private abbrev firstLabel (i : Fin b.inputs) := observe b.experiment.observation (b.experiment.first i)

private abbrev recordVector (r : TerminalRecord b) :=
  recordState b.experiment.first b.experiment.observation r b.state

private abbrev later (r : TerminalRecord b) := r.valid = true ∧ b.experiment.label r.index ≠ b.target

/-- The unnormalized return row, before averaging over histories. -/
def row (x : X) (g : G) : ℝ :=
  ∑ w, if decode w = (x,g) then returned b w else 0

omit [Fintype G] in
private theorem first_records (x : X) (g : G) :
    (∑ r : TerminalRecord b, if r.valid = true ∧ b.experiment.label r.index = b.target then
      eventMass (fun i => decode (b.experiment.first i).witness = (x,g)) (recordVector b r) else 0) =
    eventMass (fun i => firstOk b i ∧ decode (b.experiment.first i).witness = (x,g)) b.state := by
  have pull (r : TerminalRecord b) :
      (if r.valid = true ∧ b.experiment.label r.index = b.target then
        eventMass (fun i => decode (b.experiment.first i).witness = (x,g)) (recordVector b r) else 0) =
      ∑ i : Fin b.inputs, if firstLabel b i = r ∧ firstOk b i ∧ decode (b.experiment.first i).witness = (x,g)
        then ‖b.state i‖^2 else 0 := by
    unfold eventMass
    simp only [Finset.ite_sum_zero]
    apply Finset.sum_congr rfl
    intro i _
    by_cases same : firstLabel b i = r
    · subst r
      by_cases ok : firstOk b i <;> by_cases out : decode (b.experiment.first i).witness = (x,g) <;>
        simp [observe,recordState,ok,out,firstOk]
    · simp [recordState,same]
  simp_rw [pull]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (firstLabel b i)]
  · simp
  · intro r _ hr
    simp [Ne.symm hr]
  · simp

omit [Fintype G] in
/-- Sum the first endpoint over its actual measured records. In the
continuation term each first record and its posterior stay separate. -/
theorem row_split (x : X) (g : G) :
    row b decode x g =
      eventMass (fun i => firstOk b i ∧ decode (b.experiment.first i).witness = (x,g)) b.state +
      ∑ r : TerminalRecord b, if later b r then
        eventMass (fun o => lastOk b o ∧ decode (b.experiment.last o).witness = (x,g))
          (b.experiment.resume r (recordVector b r)) else 0 := by
  unfold row returned
  have swap : (∑ w, if decode w = (x,g) then ∑ r, returnRow b r (recordVector b r) w else 0) =
      ∑ r, ∑ w, if decode w = (x,g) then returnRow b r (recordVector b r) w else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    by_cases accepted : decode w = (x,g) <;> simp [accepted]
  rw [swap,← first_records b decode x g,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  by_cases valid : r.valid = true
  · by_cases matched : b.experiment.label r.index = b.target
    · have rows := OwfCommit.NativeSourceInversion.eventMass_by_output (fun i => (b.experiment.first i).witness)
        (fun _ => True) (fun w => decode w = (x,g)) (recordVector b r)
      simp only [true_and] at rows
      simp only [later,returnRow,valid,matched,and_self,ite_true,ne_eq,not_true_eq_false,and_false,ite_false,add_zero]
      rw [rows]
    · have rows := OwfCommit.NativeSourceInversion.eventMass_by_output (fun o => (b.experiment.last o).witness)
        (lastOk b) (fun w => decode w = (x,g)) (b.experiment.resume r (recordVector b r))
      simp [later,returnRow,valid,matched,OwfCommit.NativeSourceInversion.lastMatch]
      rw [rows]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases same : decode w = (x,g) <;> simp [same]
  · simp [returnRow,valid,later]

/-- Product-coordinate presentation of the two physical endpoints. The
unseeded second continuation may read the entire first observation and
act on the entire retained first register, including its seed. -/
structure ProductRead (seed : G → ℂ) where
  input : ℕ
  output : ℕ
  firstBasis : Fin input × G ≃ Fin b.inputs
  lastBasis : Fin output × G ≃ Fin b.outputs
  firstData : State (Fin input)
  lastData : TerminalRecord b → State (Fin b.inputs) →ₗᵢ[ℂ] State (Fin output)
  firstDecision : Fin input → Prop
  lastDecision : Fin output → Prop
  firstWord : Fin input → X
  lastWord : Fin output → X
  first_accept : ∀ i g, firstOk b (firstBasis (i,g)) ↔ firstDecision i
  last_accept : ∀ o g, lastOk b (lastBasis (o,g)) ↔ lastDecision o
  first_decode : ∀ i g, decode (b.experiment.first (firstBasis (i,g))).witness = (firstWord i,g)
  last_decode : ∀ o g, decode (b.experiment.last (lastBasis (o,g))).witness = (lastWord o,g)
  first_amplitude : ∀ i g, b.state (firstBasis (i,g)) = firstData i * seed g
  last_amplitude : ∀ r ψ o g, b.experiment.resume r ψ (lastBasis (o,g)) = lastData r ψ o * seed g

/-- Construct the endpoint presentation from the actual tensor-product
preparation and the actual second continuation followed by appendSeed. -/
def ProductRead.ofAppended (seed : G → ℂ) (normalized : ∑ g, ‖seed g‖^2 = 1)
    {m n : ℕ} (firstBasis : Fin m × G ≃ Fin b.inputs) (lastBasis : Fin n × G ≃ Fin b.outputs)
    (firstData : State (Fin m)) (lastData : TerminalRecord b → State (Fin b.inputs) →ₗᵢ[ℂ] State (Fin n))
    (firstDecision : Fin m → Prop) (lastDecision : Fin n → Prop)
    (firstWord : Fin m → X) (lastWord : Fin n → X)
    (first_accept : ∀ i g, firstOk b (firstBasis (i,g)) ↔ firstDecision i)
    (last_accept : ∀ o g, lastOk b (lastBasis (o,g)) ↔ lastDecision o)
    (first_decode : ∀ i g, decode (b.experiment.first (firstBasis (i,g))).witness = (firstWord i,g))
    (last_decode : ∀ o g, decode (b.experiment.last (lastBasis (o,g))).witness = (lastWord o,g))
    (first_prepared : b.state = appendSeed firstBasis seed normalized firstData)
    (last_program : ∀ rec, b.experiment.resume rec = (appendSeed lastBasis seed normalized).comp (lastData rec)) :
    ProductRead b decode seed where
  input := m
  output := n
  firstBasis := firstBasis
  lastBasis := lastBasis
  firstData := firstData
  lastData := lastData
  firstDecision := firstDecision
  lastDecision := lastDecision
  firstWord := firstWord
  lastWord := lastWord
  first_accept := first_accept
  last_accept := last_accept
  first_decode := first_decode
  last_decode := last_decode
  first_amplitude i g := by rw [first_prepared,appendSeed_apply]
  last_amplitude rec ψ o g := by
    rw [last_program]
    exact appendSeed_apply lastBasis seed normalized (lastData rec ψ) o g

private theorem product_event {I O : Type} [Fintype I] [Fintype O]
    (coords : I × G ≃ O) (ψ : State O) (φ : State I) (seed : G → ℂ)
    (product : ∀ i g, ψ (coords (i,g)) = φ i * seed g)
    (accept : O → Prop) (choose : I → Prop) (g : G)
    (pick : ∀ i s, accept (coords (i,s)) ↔ choose i ∧ s = g) :
    eventMass accept ψ = ‖seed g‖^2 * eventMass choose φ := by
  unfold eventMass
  rw [← coords.sum_comp,Fintype.sum_prod_type]
  have inner (i : I) : (∑ s : G, if accept (coords (i,s)) then ‖ψ (coords (i,s))‖^2 else 0) =
      ‖seed g‖^2 * (if choose i then ‖φ i‖^2 else 0) := by
    rw [Finset.sum_eq_single g]
    · by_cases ok : choose i <;> simp [pick,ok,product,mul_pow,mul_comm]
    · intro s _ different
      simp [pick,different]
    · simp
  simp_rw [inner,Finset.mul_sum]

variable {b decode} {seed : G → ℂ} (Q : ProductRead b decode seed)

private def unseeded (x : X) : ℝ :=
  eventMass (fun i => Q.firstDecision i ∧ Q.firstWord i = x) Q.firstData +
  ∑ r : TerminalRecord b, if later b r then
    eventMass (fun o => Q.lastDecision o ∧ Q.lastWord o = x) (Q.lastData r (recordVector b r)) else 0

/-- The measured seed of the returned witness factors out in either
endpoint. Earlier observations keep all their original weights. -/
theorem row_factor (x : X) (g : G) : row b decode x g = ‖seed g‖^2 * unseeded Q x := by
  rw [row_split]
  have head := product_event Q.firstBasis b.state Q.firstData seed Q.first_amplitude
    (fun i => firstOk b i ∧ decode (b.experiment.first i).witness = (x,g))
    (fun i => Q.firstDecision i ∧ Q.firstWord i = x) g
    (fun i s => by rw [Q.first_accept,Q.first_decode,Prod.mk.injEq,and_assoc])
  have tail (r : TerminalRecord b) := product_event Q.lastBasis (b.experiment.resume r (recordVector b r))
    (Q.lastData r (recordVector b r)) seed (Q.last_amplitude r (recordVector b r))
    (fun o => lastOk b o ∧ decode (b.experiment.last o).witness = (x,g))
    (fun o => Q.lastDecision o ∧ Q.lastWord o = x) g
    (fun o s => by rw [Q.last_accept,Q.last_decode,Prod.mk.injEq,and_assoc])
  rw [head]
  unfold unseeded
  rw [mul_add,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases used : later b r <;> simp [used,tail]

end Terminal

section Decoded

variable {X G : Type} [Fintype G] (D : DecodedFamily (X × G)) (seed : G → ℂ)

/-- The exact fresh row law on the real decoded family, for the seed
law realized by the appended normalized seed vector. -/
theorem decoded_fresh (normalized : ∑ g, ‖seed g‖^2 = 1)
    (physical : ∀ j, ProductRead (D.terminal.branch j) (D.decode j) seed)
    (x : X) (g : G) : D.mass (x,g) = ‖seed g‖^2 * ∑ g', D.mass (x,g') := by
  let U := ∑ j, (D.terminal.branch j).weight * unseeded (physical j) x
  have law (s : G) : D.mass (x,s) = ‖seed s‖^2 * U := by
    unfold DecodedFamily.mass U
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have same : (∑ w, @ite ℝ (D.decode j w = (x,s)) (Classical.propDecidable _)
        (returned (D.terminal.branch j) w) 0) =
        row (D.terminal.branch j) (D.decode j) x s := by
      unfold row
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases equal : D.decode j w = (x,s) <;> simp [equal]
    rw [same,row_factor (physical j),mul_left_comm]
  simp_rw [law]
  rw [← Finset.sum_mul,normalized,one_mul]

end Decoded

section Native

variable {n d contexts seeds range count : ℕ} {cut : Fin contexts → Fin n} {law : PMF (Fin contexts)}
  {f : Bits n → Bits d} {normal : ThresholdParameters.output n 0 < n} {F : Fingerprints d range}
  {registers : Fin seeds ≃ Fin F.experiment.seeds} {v : (schedule (d := d) cut law).Context}
  (B : Fin count → SourceTerminal.Circuit cut law f normal F registers v)
  (budget : ∑ j, (B j).weight * ‖(B j).state‖^2 ≤ 1)

/-- The source terminal circuit produces a target readout once its two
programs implement the native seed appends and basis decoders. -/
def readout (physical : ∀ j, ProductRead (B j).branch ((SourceTerminal.decoded B budget).decode j)
    (seedVector F.experiment.seedMass)) :
    TargetReadout f F ((schedule (d := d) cut law).heavy f v.1)
      (fun y => (schedule (d := d) cut law).label v.1 v.2.1 y = v.2.2) := by
  apply SourceTerminal.readout B budget
  intro x g
  have norm : ∑ s, ‖seedVector F.experiment.seedMass s‖^2 = 1 := by
    simpa only [seedVector_mass _ F.experiment.nonneg] using F.experiment.normalized
  simpa only [seedVector_mass _ F.experiment.nonneg] using
    decoded_fresh (SourceTerminal.decoded B budget) _ norm physical x g

end Native
end
end OwfCommit.CHVFreshWitness
