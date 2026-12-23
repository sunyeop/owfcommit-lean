import V19SampledWitness

/-! Retain the measured opening coordinate in the native terminal instrument.
The public transcript and control are attached by deterministic decoding. -/
namespace OwfCommit.V19HeavyWitnessInstrument

open Matrix ProverInstruments ClassicalInteraction SourceStopExecution NativeSenderOpening
open TwoPhaseCommitment CompilerTarget
open V19ReadInstrument V19SecondReadout V19PublicKey V19KeyInjection
open scoped Classical ENNReal ComplexOrder
noncomputable section

private abbrev Rect (d e : ℕ) := Matrix (Fin e) (Fin d) ℂ
private abbrev gram {d e : ℕ} (K : Rect d e) : Operator d := Kᴴ * K

private def projectCoordinate {d e : ℕ} (K : Rect d e) (z : Fin e) : Rect d e :=
  Matrix.of fun a b => if a = z then K a b else 0

private theorem sum_coordinate_gram {d e : ℕ} (K : Rect d e) :
    (∑ z, gram (projectCoordinate K z)) = gram K := by
  ext a b : 1
  simp only [gram,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,projectCoordinate,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro z _
  simp only [apply_ite star,star_zero,ite_mul,mul_ite,zero_mul,mul_zero]
  simp

/-- Refine the existing path by a basis measurement after its last gate. -/
def refineRead {X Y : Type} {d e : ℕ} (I : Read X d e) (label : Fin I.size → Fin e → Y) : Read Y d e where
  size := I.size * e
  kraus u := let (k,z) := finProdFinEquiv.symm u; projectCoordinate (I.kraus k) z
  report u := let (k,z) := finProdFinEquiv.symm u; label k z
  complete := by
    rw [← (finProdFinEquiv : Fin I.size × Fin e ≃ _).sum_comp]
    simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type,sum_coordinate_gram,I.complete]

private theorem refine_effect {X Y : Type} {d e : ℕ} (I : Read X d e)
    (label : Fin I.size → Fin e → Y) (y : Y) :
    (refineRead I label).effect y =
      ∑ k, ∑ z, if label k z = y then gram (projectCoordinate (I.kraus k) z) else 0 := by
  unfold Read.effect refineRead
  dsimp only
  rw [← (finProdFinEquiv : Fin I.size × Fin e ≃ _).sum_comp]
  simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type]

private theorem coordinate_born {d e : ℕ} (K : Rect d e) (z : Fin e) (ρ : Operator d) :
    OpeningHybrid.born (gram (projectCoordinate K z)) ρ = ((K * ρ * Kᴴ) z z).re := by
  unfold OpeningHybrid.born
  rw [← Matrix.trace_mul_cycle (projectCoordinate K z) ρ (projectCoordinate K z)ᴴ]
  congr 1
  rw [Matrix.trace,Finset.sum_eq_single z]
  · simp only [Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,projectCoordinate,Matrix.of_apply,ite_true]
  · intro a _ ne
    simp [Matrix.diag,Matrix.mul_apply,projectCoordinate,ne]
  · simp

section Fine

variable {A : TwoPhaseCommitment.Schedule} {R : PublicStop.Rule} {n : ℕ} {i : Fin (A.copies.count n)}
  {test : OpeningTest} (row : Row A R n i test) (G : V19PhysicalReadout.Dilation test.dim)

private def pathLabel {e : ℕ} (p : Path) (z : Fin e) : Option (Bool × Fin e) :=
  match p with
  | some (some (b,true)) => some (b,z)
  | _ => none

private theorem pathLabel_eq {e : ℕ} (p : Path) (z : Fin e) (b : Bool) (j : Fin e) :
    pathLabel p z = some (b,j) ↔ p = some (some (b,true)) ∧ z = j := by
  rcases p with _ | (_ | ⟨a,v⟩)
  · simp [pathLabel]
  · simp [pathLabel]
  · cases v <;> simp [pathLabel]

/-- All failed reflection paths are retained, with a single abort label. -/
def fine : Read (Option (Bool × Fin (Row.space G))) test.dim (Row.space G) :=
  refineRead (terminal row G (none : Option Unit))
    (fun k z => pathLabel ((Fintype.equivFin Path).symm k) z)

private theorem fine_effect (b : Bool) (j : Fin (Row.space G)) :
    (fine row G).effect (some (b,j)) = gram (projectCoordinate (V19NativeTrial.terminalGate row G b) j) := by
  rw [fine,refine_effect]
  change (∑ k : Fin (Fintype.card Path), ∑ z : Fin (Row.space G),
    @ite (Operator test.dim) (pathLabel ((Fintype.equivFin Path).symm k) z = some (b,j))
      (Classical.propDecidable _)
      (gram (projectCoordinate (terminalKraus row G ((Fintype.equivFin Path).symm k)) z)) 0) = _
  rw [← (Fintype.equivFin Path).sum_comp]
  simp only [Equiv.symm_apply_apply,pathLabel_eq,ite_and]
  rw [Finset.sum_eq_single (some (some (b,true)))]
  · simp only [ite_true,Finset.sum_ite_eq',Finset.mem_univ,terminalKraus_accept]
  · intro p _ different
    simp [different]
  · simp

private theorem option_pmf_ext {X : Type} [Fintype X] (μ ν : PMF (Option X))
    (live : ∀ x, μ (some x) = ν (some x)) : μ = ν := by
  have mass (p : PMF (Option X)) : p none + ∑ x, p (some x) = 1 := by
    have total := p.tsum_coe
    rw [tsum_fintype,Fintype.sum_option] at total
    exact total
  ext o
  cases o with
  | some x => exact live x
  | none =>
    have total := (mass μ).trans (mass ν).symm
    simp_rw [live] at total
    exact (ENNReal.add_left_inj (ENNReal.sum_ne_top.mpr (fun x _ => ν.apply_ne_top _))).mp total

/-- The fine instrument reads exactly the measured share and reflected
basis pair of the native row, including the abort atom. -/
theorem fine_law {m : ℕ} (prepare : OutputChannel.Channel m test.dim)
    (blank : Fin m) (s : State m) (prepared : test.state = prepare.apply s.density) :
    Quantum.law (((fine row G).afterChannel prepare).asInstrument blank) s = row.response G := by
  apply option_pmf_ext
  rintro ⟨b,j⟩
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [V19PrivateRootTrial.law_effect]
  change OpeningHybrid.born (∑ k, ((((fine row G).afterChannel prepare).asInstrument blank).kraus
    (some (b,j)) k)ᴴ * (((fine row G).afterChannel prepare).asInstrument blank).kraus
    (some (b,j)) k) s.density = _
  rw [Read.asInstrument_effect,Read.afterChannel_effect,fine_effect]
  have dual := congrArg Complex.re (prepare.trace_dual
    (gram (projectCoordinate (V19NativeTrial.terminalGate row G b) j)) s.density)
  rw [← prepared] at dual
  change OpeningHybrid.born _ test.state = OpeningHybrid.born _ s.density at dual
  rw [← dual,coordinate_born,row.response_some,ENNReal.toReal_ofReal (row.coordinate_nonneg G b j)]
  change _ = (row.output G b j j).re
  rw [V19NativeTrial.output_eq]

end Fine

open private OwfCommit.V19PrivateRootTrial.law_weight OwfCommit.V19PrivateRootTrial.trace_ref from V19PrivateRootTrial

theorem law_readout {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ}
    (J : Instrument X d) (label : X → Y) (s : State d) :
    Quantum.law (RecorderMarginals.readout J label) s = (Quantum.law J s).map label := by
  have atom {Z : Type} [Fintype Z] (K : Instrument Z d) (z : Z) :
      (Quantum.law K s z).toReal =
        RecorderMarginals.eventMass K (SourceRootReadout.unitReference s.density) (· = z) := by
    rw [OwfCommit.V19PrivateRootTrial.law_weight,RecorderMarginals.eventMass,Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ _),SourceRootReadout.unitReference_branch,
      OwfCommit.V19PrivateRootTrial.trace_ref]
  ext y
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [atom,RecorderMarginals.eventMass_readout,RecorderMarginals.eventMass, PMF.map_apply,
    tsum_fintype,ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro x _
    by_cases h : label x = y <;> simp [Function.comp_apply,h,eq_comm (a := y),atom,
      RecorderMarginals.eventMass]
  · intro x _
    split_ifs
    · exact (Quantum.law J s).apply_ne_top _
    · simp

section Native

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (I : Index F) (f : FunctionFamily d) (C : Circuit) (R : PublicStop.Rule) (n : ℕ)
private abbrev A := V19Grid.schedule I.wire f
private abbrev P := R.protocol (A I f).copies.protocol
variable (i : Fin ((A I f).copies.count n))
  (L : V19InstrumentReflection.Implementation C) (negate : Bool) (positive : 1 ≤ n)

/-- Finite terminal label. The classical transcript and control have
already been determined by the adaptive native path. -/
abbrev Result := Option (Bool × Fin C.output × Bits (F.width n))

def decode (t : Transcript) (c : C.Control) (x : Result (F := F) C n) :
    Option (V19SampledWitness.Report C (F.width n)) :=
  x.map fun (b,j,w) => ⟨t,c,b,j,w⟩

private def shortLabel (p : Position C (P I f R) n)
    (row : Row (A I f) R n i (localTest C (P I f R) n p))
    (G : V19PhysicalReadout.Dilation (localTest C (P I f R) n p).dim)
    (x : Option (Bool × Fin (Row.space G))) : Result (F := F) C n :=
  x.bind fun (b,j) => (V19UnlistedOpening.publicWord row positive).map fun w =>
    (b,Row.system G j,w)

private abbrev gates (p : Position C (P I f R) n) :=
  (V19InstrumentReflection.ofUnitary C (P I f R) n p negate
    (L.implement p.transcript p.control) (L.initialized p.transcript p.control)).gates

/-- The actual reflected Kraus family, preceded by native opening
preparation and followed by a finite witness-preserving readout. -/
def native (blank : Fin C.memory) (tape : Tape (A I f) n) (t : Transcript) (c : C.Control) :
    Instrument (Result (F := F) C n) C.memory :=
  let p : Position C (P I f R) n := ⟨tape,t,c,C.initial⟩
  match V19SecondReadout.parse (A I f) R C n i p with
  | none => V19TrialDilation.halt none C.memory
  | some row =>
    let G := gates I f C R n L negate p
    RecorderMarginals.readout (((fine row G).afterChannel (C.prepare t c)).asInstrument blank)
      (shortLabel I f C R n i positive p row G)

open private OwfCommit.V19SampledWitness.tag from V19SampledWitness

set_option maxHeartbeats 1200000 in
/-- Decoding the finite native label gives exactly the public report law,
including both preparation and reflection failures. -/
theorem native_law (blank : Fin C.memory) (p : Position C (P I f R) n) :
    (Quantum.law (native I f C R n i L negate positive blank p.tape p.transcript p.control) p.state).map
      (decode (F := F) C n p.transcript p.control) =
      V19SampledWitness.sampleTerminal I f C R n i L negate positive (some p) := by
  rcases p with ⟨tape,t,c,s⟩
  let p : Position C (P I f R) n := ⟨tape,t,c,s⟩
  let q : Position C (P I f R) n := ⟨tape,t,c,C.initial⟩
  have aborted : (Quantum.law (V19TrialDilation.halt (none : Result (F := F) C n) C.memory) s).map
      (decode (F := F) C n t c) = PMF.pure none := by
    have law : Quantum.law (V19TrialDilation.halt (none : Result (F := F) C n) C.memory) s = PMF.pure none := by
      ext x
      apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
      rw [V19PrivateRootTrial.law_effect,V19TrialDilation.effect_halt]
      cases x <;> simp [OpeningHybrid.born,PMF.pure_apply,s.normalized]
    rw [law,PMF.pure_map]
    rfl
  change (Quantum.law (native I f C R n i L negate positive blank tape t c) s).map
      (decode (F := F) C n t c) = V19SampledWitness.sampleTerminal I f C R n i L negate positive (some p)
  unfold native V19SampledWitness.sampleTerminal
  dsimp only
  by_cases normal : (A I f).normal n = true
  · cases header : ((A I f).setup n).parseHeader (r₁ := (A I f).firstRounds n)
        ((A I f).copies.readCopy n t i) with
    | none =>
      erw [V19NativeTrial.parse_missing I f C R n i q normal header,
        V19NativeTrial.parse_missing I f C R n i p normal header]
      exact aborted
    | some head =>
      erw [V19NativeTrial.parse_present I f C R n i q normal head header,
        V19NativeTrial.parse_present I f C R n i p normal head header]
      by_cases second : head.second = true
      · simp only [dite_eq_left second]
        rw [law_readout,PMF.map_comp]
        let row : Row (A I f) R n i (localTest C (P I f R) n p) :=
          ⟨t,fun _ => rfl,normal,head,header,second⟩
        let G := gates I f C R n L negate p
        have law := fine_law row G (C.prepare t c) blank s rfl
        rw [← law]
        congr 1
        funext x
        cases x with
        | none => rfl
        | some x =>
          obtain ⟨b,j⟩ := x
          change (decode (F := F) C n t c)
            ((V19UnlistedOpening.publicWord row positive).map (fun w => (b,Row.system G j,w))) =
              (V19UnlistedOpening.publicWord row positive).map (fun w => ⟨t,c,b,Row.system G j,w⟩)
          simp [decode,Function.comp_def]
      · simp only [dite_eq_right second]
        exact aborted
  · simp only [V19SecondReadout.parse,dite_eq_right normal]
    exact aborted

end Native
end
end OwfCommit.V19HeavyWitnessInstrument
