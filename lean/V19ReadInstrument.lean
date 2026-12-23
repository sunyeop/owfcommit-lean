import V19NativeTrial

/-! Kraus operators of the unfiltered native branch-two reflection. The
raw word label depends on the public first opening. -/
namespace OwfCommit.V19ReadInstrument

open Matrix ClassicalInteraction CompilerTarget TwoPhaseCommitment NativeSenderOpening
open V19NativeTrial V19SecondReadout
open scoped Classical ENNReal
noncomputable section

private abbrev Rect (d e : ℕ) := Matrix (Fin e) (Fin d) ℂ
private abbrev gram {d e : ℕ} (K : Rect d e) : Operator d := Kᴴ * K

/-- Finite Kraus readout retaining the output, including its reflection workspace. -/
structure Read (X : Type) (d e : ℕ) where
  size : ℕ
  kraus : Fin size → Rect d e
  report : Fin size → X
  complete : ∑ k, gram (kraus k) = 1

namespace Read

variable {X : Type} {d e : ℕ} (I : Read X d e)

def effect (x : X) : Operator d := ∑ k, if I.report k = x then gram (I.kraus k) else 0

def branch (x : X) (ρ : Operator d) : Operator e :=
  ∑ k, if I.report k = x then I.kraus k * ρ * (I.kraus k)ᴴ else 0

theorem trace_branch (x : X) (ρ : Operator d) :
    (I.branch x ρ).trace = (I.effect x * ρ).trace := by
  rw [branch,effect,Matrix.sum_mul,Matrix.trace_sum,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : I.report k = x
  · simp only [h,ite_true]
    exact Matrix.trace_mul_cycle (I.kraus k) ρ (I.kraus k)ᴴ
  · simp [h]

/-- Include the actual opening preparation in the Kraus paths. -/
def afterChannel {m : ℕ} (P : OutputChannel.Channel m d) : Read X m e where
  size := I.size * P.rank
  kraus k := let (i,j) := finProdFinEquiv.symm k; I.kraus i * P.kraus j
  report k := I.report (finProdFinEquiv.symm k).1
  complete := by
    rw [← (finProdFinEquiv : Fin I.size × Fin P.rank ≃ _).sum_comp]
    simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type,gram,Matrix.conjTranspose_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ j, (P.kraus j)ᴴ * (∑ k, gram (I.kraus k)) * P.kraus j := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = 1 := by simp only [I.complete,Matrix.mul_one,P.complete]

theorem afterChannel_effect {m : ℕ} (P : OutputChannel.Channel m d) (x : X) :
    (I.afterChannel P).effect x = P.pullback (I.effect x) := by
  unfold effect afterChannel OutputChannel.Channel.pullback
  dsimp only
  rw [← (finProdFinEquiv : Fin I.size × Fin P.rank ≃ _).sum_comp]
  simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  split <;> simp [*,gram,Matrix.conjTranspose_mul,Matrix.mul_assoc]

variable [Fintype X]

private def coordinate (blank : Fin d) (K : Rect d e) (z : Fin e) : Operator d :=
  Matrix.of fun a b => if a = blank then K z b else 0

private theorem coordinate_gram (blank : Fin d) (K : Rect d e) :
    (∑ z, gram (coordinate blank K z)) = gram K := by
  ext a b : 1
  simp only [gram,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,coordinate,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro z _
  simp only [apply_ite star, star_zero, ite_mul, mul_ite, zero_mul, mul_zero]
  simp

private def squareKraus (blank : Fin d) (x : X) (r : Fin (I.size * e)) : Operator d :=
  let (k,z) := finProdFinEquiv.symm r
  if I.report k = x then coordinate blank (I.kraus k) z else 0

omit [Fintype X] in
private theorem square_sum (blank : Fin d) (x : X) :
    (∑ r, gram (I.squareKraus blank x r)) = I.effect x := by
  rw [← (finProdFinEquiv : Fin I.size × Fin e ≃ _).sum_comp]
  simp only [squareKraus,Equiv.symm_apply_apply,Fintype.sum_prod_type,effect]
  apply Finset.sum_congr rfl
  intro k _
  by_cases seen : I.report k = x
  · simpa only [seen,ite_true] using coordinate_gram blank (I.kraus k)
  · simp [seen,gram]

/-- If the terminal register will be discarded, represent the same effects
on the input register by resetting it to a fixed basis state. -/
def asInstrument (blank : Fin d) : Instrument X d where
  rank _ := I.size * e
  kraus := I.squareKraus blank
  complete := by
    simp_rw [show ∀ x, (∑ k, (I.squareKraus blank x k)ᴴ * I.squareKraus blank x k) = I.effect x from I.square_sum blank]
    unfold effect
    rw [Finset.sum_comm]
    simpa using I.complete

theorem asInstrument_effect (blank : Fin d) (x : X) :
    (∑ k, ((I.asInstrument blank).kraus x k)ᴴ * (I.asInstrument blank).kraus x k) = I.effect x :=
  I.square_sum blank x

/-- In the coherent dilation, the physical output coordinate remains in
the workspace alongside its gate path and reported label. -/
theorem coherent_entry (blank a b : Fin d) (x : X) (k : Fin I.size) (z : Fin e) :
    let N := I.asInstrument blank
    InstrumentDilation.embed N (InstrumentDilation.coordinate N (a,some ⟨x,finProdFinEquiv (k,z)⟩)) b =
      if I.report k = x ∧ a = blank then I.kraus k z b else 0 := by
  simp only [InstrumentDilation.embed_coordinate]
  simp [asInstrument,squareKraus,coordinate,ite_and]
  split <;> rfl

end Read

private theorem select_star {d : ℕ} (p : Fin d → Bool) :
    (EdgeDephasing.selectionProjector p)ᴴ = EdgeDephasing.selectionProjector p := by
  rw [EdgeDephasing.selectionProjector,Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  cases h : p i <;> simp [h]

private theorem select_sq {d : ℕ} (p : Fin d → Bool) :
    EdgeDephasing.selectionProjector p * EdgeDephasing.selectionProjector p = EdgeDephasing.selectionProjector p := by
  rw [EdgeDephasing.selectionProjector, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  cases p i <;> simp

private theorem complement_gram {d : ℕ} {P : Operator d} (herm : Pᴴ = P) (sq : P * P = P) :
    gram (1-P) = 1-P := by
  rw [gram, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, herm, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, sq, sub_self, sub_zero]
  rw [Matrix.one_mul]

private theorem reflect_iso {d : ℕ} (G : V19PhysicalReadout.Dilation d) :
    gram (V19PhysicalReadout.reflect G) = 1 := by
  simp only [V19PhysicalReadout.reflect, two_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, G.hermitian, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, G.projective]
  abel

private theorem gram_comp {d e m : ℕ} (Q : Rect e m) (K : Rect d e) :
    gram (Q * K) = Kᴴ * gram Q * K := by simp [gram,Matrix.conjTranspose_mul,Matrix.mul_assoc]

private theorem phase_iso {d : ℕ} (bs : List (Fin d → Bool)) (j : ℕ) : gram (phaseProduct bs j) = 1 := by
  induction bs generalizing j with
  | nil => simp [phaseProduct]
  | cons b bs ih =>
    cases j with
    | zero => simp [phaseProduct]
    | succ j =>
      rw [phaseProduct, gram_comp, ih, Matrix.mul_one]
      change (XorHybrid.bitPhaseMatrix b)ᴴ * XorHybrid.bitPhaseMatrix b = 1
      unfold XorHybrid.bitPhaseMatrix
      rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
      congr 1
      funext i
      cases h : b i <;> simp [h]

section Terminal

variable {A : Schedule} {R : PublicStop.Rule} {n : ℕ} {i : Fin (A.copies.count n)}
  {test : OpeningTest} (row : Row A R n i test) (G : V19PhysicalReadout.Dilation test.dim)

private abbrev valid := EdgeDephasing.selectionProjector row.accepted
private abbrev entered (b : Bool) := row.sector G b *
  (G.init * phaseProduct (A.copies.honestOpening.shareLabels test n) row.shareIndex.val * valid row)
private abbrev rotated (b : Bool) := V19PhysicalReadout.reflect G * entered row G b
private abbrev sectors := EdgeDephasing.selectionProjector (row.accepted ∘ Row.system G)

private theorem sum_sectors : (∑ b : Bool, row.sector G b) = sectors row G := by
  ext j k : 1
  by_cases same : j = k
  · subst k
    cases ha : row.accepted (Row.system G j) <;> cases hb : row.share (Row.system G j) <;>
      simp [Row.sector, sectors, EdgeDephasing.selectionProjector, Row.pick,ha,hb]
  · simp [Row.sector, sectors, EdgeDephasing.selectionProjector,same]

private theorem sector_gram (b : Bool) : gram (row.sector G b) = row.sector G b := by
  change (row.sector G b)ᴴ * row.sector G b = _
  rw [show (row.sector G b)ᴴ = row.sector G b from select_star _]
  exact select_sq (row.pick b ∘ Row.system G)

private theorem reject_sector_gram (b : Bool) : gram (1-row.sector G b) = 1-row.sector G b :=
  complement_gram (select_star _) (select_sq _)

/-- Reject before verification, reject outside both share sectors, or record
the measured share and the result of opposite-sector verification. -/
abbrev Path := Option (Option (Bool × Bool))

def terminalKraus : Path → Rect test.dim (Row.space G)
  | none => G.init * (1-valid row)
  | some none => (1-sectors row G) *
      (G.init * phaseProduct (A.copies.honestOpening.shareLabels test n) row.shareIndex.val * valid row)
  | some (some (b,false)) => (1-row.sector G (!b)) * rotated row G b
  | some (some (b,true)) => row.sector G (!b) * rotated row G b

theorem terminalKraus_accept (b : Bool) : terminalKraus row G (some (some (b,true))) = terminalGate row G b := by
  simp [terminalKraus,terminalGate,rotated,entered,Row.transitionGate,Matrix.mul_assoc]

set_option maxHeartbeats 800000 in
private theorem terminal_complete : (∑ p : Path, gram (terminalKraus row G p)) = 1 := by
  let q := valid row
  let common := G.init * phaseProduct (A.copies.honestOpening.shareLabels test n) row.shareIndex.val * q
  have rejected : gram (G.init * (1-q)) = 1-q := by
    rw [gram_comp,show gram G.init = 1 from G.init_iso,Matrix.mul_one]
    exact complement_gram (select_star _) (select_sq _)
  have commonIso : gram common = q := by
    change gram ((G.init * _) * q) = _
    rw [gram_comp,gram_comp,show gram G.init = 1 from G.init_iso,Matrix.mul_one]
    change qᴴ * gram (phaseProduct _ _) * q = _
    rw [phase_iso,Matrix.mul_one]
    rw [show qᴴ = q from select_star row.accepted]
    exact select_sq row.accepted
  have outcomes (b : Bool) : gram (row.sector G (!b) * rotated row G b) +
      gram ((1-row.sector G (!b)) * rotated row G b) = commonᴴ * row.sector G b * common := by
    rw [add_comm]
    rw [gram_comp,gram_comp]
    rw [reject_sector_gram,sector_gram,
      ← Matrix.add_mul,← Matrix.mul_add,sub_add_cancel,Matrix.mul_one]
    change gram (rotated row G b) = _
    rw [show gram (rotated row G b) = gram (entered row G b) by
      rw [gram_comp,reflect_iso,Matrix.mul_one]]
    rw [gram_comp,sector_gram]
  have splitMass : (∑ b : Bool, (commonᴴ * row.sector G b * common)) = commonᴴ * sectors row G * common := by
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, sum_sectors]
  simp only [Fintype.sum_option,Fintype.sum_prod_type,terminalKraus,outcomes,Fintype.sum_bool]
  change gram (G.init * (1-q)) + (gram ((1-sectors row G) * common) +
    ((commonᴴ * row.sector G true * common) + (commonᴴ * row.sector G false * common))) = _
  have total := splitMass
  rw [Fintype.sum_bool] at total
  rw [rejected,total,gram_comp,complement_gram (select_star _) (select_sq _),← Matrix.add_mul,
    ← Matrix.mul_add,sub_add_cancel,Matrix.mul_one]
  change 1-q + gram common = 1
  rw [commonIso,sub_add_cancel]

variable {Y : Type} (word : Option Y)

private def report : Path → Option Y
  | some (some (_,true)) => word
  | _ => none

/-- The physical acceptance projections and reflection do not depend on
the recorded list or on a comparison with another hash. -/
def terminal : Read (Option Y) test.dim (Row.space G) where
  size := Fintype.card Path
  kraus k := terminalKraus row G ((Fintype.equivFin Path).symm k)
  report k := report word ((Fintype.equivFin Path).symm k)
  complete := by
    rw [← (Fintype.equivFin Path).sum_comp]
    simpa only [Equiv.symm_apply_apply] using terminal_complete row G

private def rejectWeight : Operator test.dim := gram (terminalKraus row G none) +
  (gram (terminalKraus row G (some none)) + ∑ b : Bool, gram (terminalKraus row G (some (some (b,false)))))

private theorem rejectWeight_eq : rejectWeight row G = 1 - terminalEffect row G := by
  have mass := terminal_complete row G
  apply eq_sub_of_add_eq
  simp only [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool] at mass
  simp only [rejectWeight,terminalEffect,← terminalKraus_accept,Fintype.sum_bool]
  rw [← mass]
  abel

private theorem terminal_effect_split (x : Option Y) : (terminal row G word).effect x =
    (if (none : Option Y) = x then rejectWeight row G else 0) +
      (if word = x then terminalEffect row G else 0) := by
  unfold Read.effect terminal
  dsimp only
  rw [← (Fintype.equivFin Path).sum_comp]
  simp only [Equiv.symm_apply_apply,Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,report,
    rejectWeight,terminalEffect,← terminalKraus_accept]
  by_cases h : (none : Option Y) = x <;> by_cases h' : word = x <;> simp only [h,h',ite_true,ite_false] <;> abel

theorem terminal_effect (x : Option Y) : (terminal row G word).effect x = wordEffect word (terminalEffect row G) x := by
  rw [terminal_effect_split,rejectWeight_eq]
  cases word with
  | none => cases x <;> simp [wordEffect]
  | some y => cases x <;> simp [wordEffect,eq_comm]

/-- The raw-word branch retains the reflected opening and workspace states,
with the two measured share outcomes mixed at their Born weights. -/
theorem terminal_branch_success (y : Y) (ρ : Operator test.dim) :
    (terminal row G (some y)).branch (some y) ρ =
      ∑ b : Bool, terminalGate row G b * ρ * (terminalGate row G b)ᴴ := by
  unfold Read.branch terminal
  dsimp only
  rw [← (Fintype.equivFin Path).sum_comp]
  simp only [Equiv.symm_apply_apply,Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,
    report,reduceCtorEq,ite_false,ite_true,terminalKraus_accept,add_zero,zero_add]

end Terminal

section Native

open V19PublicKey V19KeyInjection V19RecordedRun

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (I : Index F) (f : FunctionFamily d) (C : Circuit) (R : PublicStop.Rule) (n : ℕ)

private abbrev A := V19Grid.schedule I.wire f
private abbrev P := R.protocol (A I f).copies.protocol

variable (i : Fin ((A I f).copies.count n)) (L : V19InstrumentReflection.Implementation C)
  (negate : Bool) (positive : 1 ≤ n)

private def reject {X : Type} (x : X) (m : ℕ) : Read X m m where
  size := 1
  kraus _ := 1
  report _ := x
  complete := by simp

private def terminalLabel (screen : Bits (F.width n) → Bool) (x : Option (Bits (F.width n))) :=
  x.filter screen

/-- A readable report may be relabeled after the terminal computation.
The rectangular part consists of the actual preparation and reflection. -/
def nativeReport (screen : Bits (F.width n) → Bool) (blank : Fin C.memory)
    (tape : Tape (A I f) n) (t : Transcript) (c : C.Control) : Instrument (Option (Bits (F.width n))) C.memory :=
  let p : Position C (P I f R) n := ⟨tape,t,c,C.initial⟩
  match V19SecondReadout.parse (A I f) R C n i p with
  | none => (reject none C.memory).asInstrument blank
  | some row =>
    let physical := V19InstrumentReflection.ofUnitary C (P I f R) n p negate (L.implement t c) (L.initialized t c)
    let read := terminal row physical.gates (terminalLabel n screen (V19UnlistedOpening.publicWord row positive))
    (read.afterChannel (C.prepare t c)).asInstrument blank

/-- This is the native instrument. A successful reflection reports its raw
word, and no step of this instrument takes a saved list. -/
abbrev native := nativeReport I f C R n i L negate positive (fun _ => true)

theorem nativeReport_effect (screen : Bits (F.width n) → Bool) (blank : Fin C.memory)
    (tape : Tape (A I f) n) (t : Transcript) (c : C.Control) (x : Option (Bits (F.width n))) :
    let N := nativeReport I f C R n i L negate positive screen blank tape t c
    (∑ k, (N.kraus x k)ᴴ * N.kraus x k) =
      let p : Position C (P I f R) n := ⟨tape,t,c,C.initial⟩
      match V19SecondReadout.parse (A I f) R C n i p with
      | none => wordEffect none 0 x
      | some row =>
        let physical := V19InstrumentReflection.ofUnitary C (P I f R) n p negate (L.implement t c) (L.initialized t c)
        (C.prepare t c).pullback (wordEffect ((V19UnlistedOpening.publicWord row positive).filter screen)
          (terminalEffect row physical.gates) x) := by
  dsimp only [nativeReport]
  split
  · rw [Read.asInstrument_effect]
    cases x with
    | none =>
      simp only [Read.effect,reject,wordEffect,ite_true]
      change (∑ _ : Fin 1, gram (1 : Operator C.memory)) = 1
      simp [gram]
    | some w => simp [reject,Read.effect,wordEffect]
  · rw [Read.asInstrument_effect]
    erw [Read.afterChannel_effect,terminal_effect]
    rfl

/-- The old fresh-word test is the same reflection with a filter only on
the final classical report. This equality includes the failure label. -/
theorem screened_effect {W : ℕ} (saved : Slots F n W) (blank : Fin C.memory)
    (tape : Tape (A I f) n) (t : Transcript) (c : C.Control) (x : Option (Bits (F.width n))) :
    let N := nativeReport I f C R n i L negate positive (fun w => decide (w ∉ V19RecordedSecond.savedWords n saved)) blank tape t c
    (∑ k, (N.kraus x k)ᴴ * N.kraus x k) = freshTerminalEffect I f C R n i L negate positive saved tape t c x :=
  nativeReport_effect I f C R n i L negate positive _ blank tape t c x

theorem native_atom (blank : Fin C.memory) (p : Position C (P I f R) n) (x : Option (Bits (F.width n))) :
    ((V19ForcedCertificate.reflectedWords I f C R n i L negate positive (some p)) x).toReal =
      let N := native I f C R n i L negate positive blank p.tape p.transcript p.control
      OpeningHybrid.born (∑ k, (N.kraus x k)ᴴ * N.kraus x k) p.state.density := by
  let empty : Slots F n 0 := fun j => Fin.elim0 j
  have fresh : (fun w => decide (w ∉ V19RecordedSecond.savedWords n empty)) = (fun _ => true) := by
    funext w
    simp [V19RecordedSecond.savedWords,empty]
  have law := freshTerminal_atom I f C R n i L negate positive empty p x
  unfold V19ForcedCertificate.freshRead at law
  change ((((V19ForcedCertificate.reflectedWords I f C R n i L negate positive (some p)).map
    (Option.filter fun w => decide (w ∉ V19RecordedSecond.savedWords n empty))) x).toReal) = _ at law
  have idFilter : Option.filter (fun _ : Bits (F.width n) => true) = id := by
    funext w
    cases w <;> rfl
  erw [fresh,idFilter,PMF.map_id] at law
  erw [← screened_effect I f C R n i L negate positive empty blank,fresh] at law
  exact law

/-- Use the unfiltered physical detector as the terminal of an adaptive
native sender circuit. -/
def rawTerminal (blank : Fin C.memory) : BornRead (C := C) (P := P I f R) (n := n)
    (X := Option (Bits (F.width n))) where
  law p := V19ForcedCertificate.reflectedWords I f C R n i L negate positive (some p)
  effect tape t c x :=
    let N := native I f C R n i L negate positive blank tape t c
    ∑ k, (N.kraus x k)ᴴ * N.kraus x k
  atom := native_atom I f C R n i L negate positive blank

theorem rawTerminal_run (blank : Fin C.memory) (p : Option (Position C (P I f R) n)) :
    (rawTerminal I f C R n i L negate positive blank).run none p =
      V19ForcedCertificate.reflectedWords I f C R n i L negate positive p := by
  cases p <;> rfl

end Native

end
end OwfCommit.V19ReadInstrument
