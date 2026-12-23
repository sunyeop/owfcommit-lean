import V19SenderPhysicalCollision

/-! Obtain the compiler's acceptance projection from the actual reversible
implementation of the distinguisher's Boolean instrument. -/
namespace OwfCommit.V19InstrumentReflection
open ClassicalInteraction Matrix InstrumentDilation NativeSenderOpening CompilerTarget
open scoped Classical ComplexOrder
noncomputable section
variable {d : ℕ} (I : Instrument Bool d)

private def flag (b : Bool) (i : Fin (d*workspace I)) : Bool :=
  (((coordinate I).symm i).2).any (fun o => o.1 == b)
private def projector (b : Bool) : Operator (d*workspace I) :=
  EdgeDephasing.selectionProjector (flag I b)

private theorem flag_record (b : Bool) (u : Fin d) (r : Record I) :
    flag I b (coordinate I (u,r)) = r.any (fun o => o.1 == b) := by simp [flag]

private theorem projected_row (b : Bool) (u j : Fin d) (r : Record I) :
    (projector I b * embed I) (coordinate I (u,r)) j =
      if r.any (fun o => o.1 == b) then embed I (coordinate I (u,r)) j else 0 := by
  simp only [projector,EdgeDephasing.selectionProjector,Matrix.diagonal_mul,flag_record,ite_mul,one_mul,zero_mul]

theorem compressed_embed (b : Bool) :
    (embed I)ᴴ * (projector I b * embed I) = readEffect I b := by
  ext i j : 1
  rw [Matrix.mul_apply, ← (coordinate I).sum_comp]
  let term := fun (u : Fin d) (r : Record I) =>
    star (embed I (coordinate I (u,r)) i) * (projector I b * embed I) (coordinate I (u,r)) j
  change (∑ p : Fin d × Record I, term p.1 p.2) = _
  rw [Fintype.sum_prod_type_right' term,Fintype.sum_option,Fintype.sum_sigma,Fintype.sum_bool]
  simp only [term,projected_row,embed_coordinate]
  cases b <;> simp [readEffect,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]

variable (U : Matrix.unitaryGroup (Fin (d*workspace I)) ℂ)
private abbrev V := (U : Operator (d*workspace I))

def gates (b : Bool) : V19PhysicalReadout.Dilation d where
  workspace := workspace I
  blank := blank I
  accept := (V I U)ᴴ * projector I b * V I U
  hermitian := by
    have proj : (projector I b)ᴴ = projector I b := by
      simp [projector,EdgeDephasing.selectionProjector]
    simp [Matrix.conjTranspose_mul,proj,Matrix.mul_assoc]
  projective := by
    have proj : projector I b * projector I b = projector I b := by
      simp [projector,EdgeDephasing.selectionProjector,Matrix.diagonal_mul_diagonal]
    have unit : V I U * (V I U)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
    calc
      _ = (V I U)ᴴ * (projector I b * (V I U * (V I U)ᴴ) * projector I b) * V I U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [unit,Matrix.mul_one,proj]

theorem compression (initialized : V I U * zeroEmbedding d (blank I) = embed I) (b : Bool) :
    (gates I U b).initᴴ * (gates I U b).accept * (gates I U b).init = readEffect I b := by
  let J := zeroEmbedding d (blank I)
  change Jᴴ * ((V I U)ᴴ * projector I b * V I U) * J = _
  calc
    _ = (V I U * J)ᴴ * (projector I b * (V I U * J)) := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by rw [show V I U * J = embed I from initialized]; exact compressed_embed I b

/-- An implemented unitary that stores the instrument's Kraus outputs in
the labeled output register supplies the row evidence for either orientation. -/
def ofUnitary (C : NativeSenderOpening.Circuit) (P : BitProtocol) (n : ℕ)
    (p : Position C P n) (negate : Bool)
    (U : Matrix.unitaryGroup (Fin (C.output*workspace (C.distinguish p.transcript p.control))) ℂ)
    (initialized : (U : Operator _) * zeroEmbedding C.output (blank (C.distinguish p.transcript p.control)) =
      embed (C.distinguish p.transcript p.control)) :
    V19SenderPhysicalCollision.RowDilation (localTest C P n p) negate where
  gates := gates (C.distinguish p.transcript p.control) U (!negate)
  compression := by
    refine (compression _ _ initialized (!negate)).trans ?_
    let J := C.distinguish p.transcript p.control
    change readEffect J (!negate) = if negate then 1 - readEffect J true else readEffect J true
    cases negate
    · rfl
    · have total := J.complete
      change (∑ b, readEffect J b) = 1 at total
      rw [Fintype.sum_bool] at total
      simp [← total]

section Circuit
variable (C : NativeSenderOpening.Circuit)

/-- One realization for the entire distinguisher, fixed before selecting a
target, a terminal record, or an orientation. -/
structure Implementation where
  implement : (t : Transcript) → (c : C.Control) →
    Matrix.unitaryGroup (Fin (C.output*workspace (C.distinguish t c))) ℂ
  initialized : ∀ t c, (implement t c : Operator _) *
    zeroEmbedding C.output (blank (C.distinguish t c)) = embed (C.distinguish t c)

/-- Every finite Kraus description has a reversible finite-dimensional
realization. This construction uses basis completion and has no runtime bound. -/
def finiteImplementation : Implementation C where
  implement t c := InstrumentDilation.unitary (C.distinguish t c)
  initialized t c := InstrumentDilation.unitary_initialized (C.distinguish t c)

variable (L : Implementation C)
  {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : V19Grid.KeyWire F) (f : FunctionFamily d)
  (R : PublicStop.Rule) (n : ℕ) (i : Fin ((V19Grid.schedule K f).copies.count n))
  (negate : Bool) (target : Bits (F.width n))

def rows : V19SenderPhysicalCollision.Dilations K f R C n i negate target :=
  fun p _ _ _ _ => ofUnitary C _ n p negate (L.implement p.transcript p.control)
    (L.initialized p.transcript p.control)

private abbrev scheduled := V19Grid.schedule K f
private abbrev publicProtocol := R.protocol (scheduled K f).copies.protocol
private abbrev terminal := Position C (publicProtocol K f R) n

/-- Read the candidate with the instrument used in this run and apply the
native collision predicate. A skipped terminal outcome is an ordinary failure. -/
def attempt (positive : 1 ≤ n) : Option (terminal C K f R n) → PMF Bool
  | none => PMF.pure false
  | some p => match V19SenderCollision.parse (scheduled K f) R C n i p with
    | none => PMF.pure false
    | some D =>
      if F.targetHashGame.hash n D.decodedKey target = D.head.hash then
        ((V19PhysicalReadout.response D
          (gates (C.distinguish p.transcript p.control) (L.implement p.transcript p.control) (!negate))
          positive target).map (accepts (F.targetHashGame.hash n D.decodedKey) target))
      else PMF.pure false

def experiment (positive : 1 ≤ n) : PMF Bool :=
  (run C (publicProtocol K f R) n (R.valid n)).bind (attempt C L K f R n i negate target positive)

theorem experiment_true (positive : 1 ≤ n) :
    (experiment C L K f R n i negate target positive true).toReal =
      V19SenderPhysicalCollision.measuredMass K f R C n i negate target
        (rows C L K f R n i negate target) positive := by
  let μ := run C (publicProtocol K f R) n (R.valid n)
  let e := index C (publicProtocol K f R) n (R.valid n)
  let trial := attempt C L K f R n i negate target positive
  have score (o : μ.support) : (trial o.val true).toReal =
      V19SenderPhysicalCollision.success K f R C n i negate target
        (rows C L K f R n i negate target) positive o := by
    rcases o with ⟨_ | p,supported⟩
    · simp [trial,attempt,V19SenderPhysicalCollision.success]
    · simp only [V19SenderPhysicalCollision.success]
      split
      · rename_i skipped
        simp [trial,attempt,skipped]
      · rename_i D parsed
        by_cases hit : F.targetHashGame.hash n D.decodedKey target = D.head.hash
        · simp only [trial,attempt,parsed,hit,ite_true,dite_true]
          rfl
        · simp [trial,attempt,parsed,hit]
  change ((μ.bind trial) true).toReal = _
  rw [PMF.bind_apply]
  have subset : Function.support (fun p => μ p * trial p true) ⊆ μ.support :=
    fun p hp => (PMF.mem_support_iff μ p).mpr (mul_ne_zero_iff.mp hp).1
  rw [← tsum_subtype_eq_of_support_subset subset,← e.tsum_eq (fun p => μ p.val * trial p.val true),
    tsum_fintype,ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul,score]
    rfl
  · exact fun j _ => ENNReal.mul_ne_top (μ.apply_ne_top _) ((trial _).apply_ne_top _)

/-- The aggregate first-branch bound for a single reversible implementation
of the very instrument used by the opening test. -/
theorem sender_collision (positive : 1 ≤ n) :
    4*(V19SenderCollision.selectedGap R C n K f i positive negate target)^2 ≤
      V19SenderCollision.selectedVerifiedMass R C n K f i positive negate target *
      (experiment C L K f R n i negate target positive true).toReal := by
  rw [experiment_true]
  exact V19SenderPhysicalCollision.squared_selected_gap_le_measured_collision K f R C n i negate target
    (rows C L K f R n i negate target) positive

end Circuit
end
end OwfCommit.V19InstrumentReflection
