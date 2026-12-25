import InstrumentComposition
import V19SlotProofUnitary
import V19ReadInstrument
import V19SourceAbort

/-! A finite native sender continuation, with all adaptive reports and
public aborts retained, has a single word-recording instrument. -/
namespace OwfCommit.V19TrialDilation

open ClassicalInteraction CompilerTarget Matrix NativeSenderOpening ProverInstruments
open scoped Classical ENNReal
noncomputable section

section Instrument

variable {Ω X : Type} [Fintype Ω] [Fintype X] {d : ℕ}

/-- The effect read on the initialized private register. -/
def effect (I : Instrument X d) (x : X) : Operator d :=
  ∑ j, (I.kraus x j)ᴴ * I.kraus x j

theorem effect_thenBranch (I : Instrument Ω d) (J : Ω → Instrument X d) (x : X) :
    effect (InstrumentComposition.thenBranch I J) x =
      ∑ o, ∑ j, (I.kraus o j)ᴴ * effect (J o) x * I.kraus o j := by
  let Path := Σ o, Fin (I.rank o) × Fin ((J o).rank x)
  let e : Path ≃ Fin (Fintype.card Path) := Fintype.equivFin _
  let weight (p : Path) := ((J p.1).kraus x p.2.2 * I.kraus p.1 p.2.1)ᴴ *
    ((J p.1).kraus x p.2.2 * I.kraus p.1 p.2.1)
  change (∑ u, weight (e.symm u)) = _
  rw [e.symm.sum_comp, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro o _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  simp only [weight, effect, Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

/-- Report a fixed result without changing the private register. -/
def halt (x : X) (d : ℕ) : Instrument X d where
  rank _ := 1
  kraus y _ := if y = x then 1 else 0
  complete := by
    simp only [Fintype.sum_unique]
    simp_rw [show ∀ y : X, (if y = x then (1 : Operator d) else 0)ᴴ * (if y = x then 1 else 0) =
      if y = x then 1 else 0 from fun y => by by_cases h : y = x <;> simp [h]]
    simp

@[simp] theorem effect_halt (x y : X) : effect (halt x d) y = if y = x then 1 else 0 := by
  change (∑ _ : Fin 1, (if y = x then (1 : Operator d) else 0)ᴴ * (if y = x then 1 else 0)) = _
  simp only [Fintype.sum_unique]
  by_cases eq : y = x <;> simp [eq]

/-- The initialized coherent workspace of the word-recording instrument. -/
abbrev init (I : Instrument X d) :=
  InstrumentDilation.zeroEmbedding d (InstrumentDilation.blank I)

/-- Swap the blank and recorded subspaces and fix their common orthogonal complement.
The choice is explicit because the repair loop also acts on a nonblank register. -/
abbrev forward (I : Instrument X d) := V19SlotProofUnitary.unitary I

theorem forward_initialized (I : Instrument X d) :
    (forward I : Operator (d * InstrumentDilation.workspace I)) * init I =
      InstrumentDilation.embed I := V19SlotProofUnitary.unitary_initialized I

/-- The inverse returns to the same initialized subspace before the word
is measured or reset. -/
theorem reverse_initialized (I : Instrument X d) :
    (forward I : Operator (d * InstrumentDilation.workspace I))ᴴ * InstrumentDilation.embed I = init I := by
  rw [← forward_initialized I, ← Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose,
    Unitary.coe_star_mul_self, Matrix.one_mul]

/-- `none` is the blank workspace. A recorded abort is `some abort`. -/
def readLabel (I : Instrument X d) (j : Fin (d * InstrumentDilation.workspace I)) : Option X :=
  ((InstrumentDilation.coordinate I).symm j).2.map Sigma.fst

@[simp] theorem readLabel_record (I : Instrument X d) (k : Fin d) (x : X) (j : Fin (I.rank x)) :
    readLabel I (InstrumentDilation.coordinate I (k, some ⟨x,j⟩)) = some x := by
  simp [readLabel]

/-- Select a predicate on the retained word after the coherent forward run. -/
def projector (I : Instrument X d) (pick : X → Bool) : Operator (d * InstrumentDilation.workspace I) :=
  EdgeDephasing.selectionProjector fun j => (readLabel I j).any pick

theorem projector_hermitian (I : Instrument X d) (pick : X → Bool) :
    (projector I pick)ᴴ = projector I pick := by
  simp [projector,EdgeDephasing.selectionProjector]

theorem projector_idempotent (I : Instrument X d) (pick : X → Bool) :
    projector I pick * projector I pick = projector I pick := by
  simp [projector,EdgeDephasing.selectionProjector,Matrix.diagonal_mul_diagonal]

private theorem projected_coordinate (I : Instrument X d) (pick : X → Bool) (u j : Fin d)
    (o : InstrumentDilation.Record I) :
    (projector I pick * InstrumentDilation.embed I) (InstrumentDilation.coordinate I (u,o)) j =
      if o.any (fun r => pick r.1) then InstrumentDilation.embed I (InstrumentDilation.coordinate I (u,o)) j else 0 := by
  cases o <;> simp [projector,EdgeDephasing.selectionProjector,Matrix.diagonal_mul,readLabel]

/-- The selected workspace read compresses to the sum of precisely the
retained outcome effects on the initial register. -/
theorem compress_projector (I : Instrument X d) (pick : X → Bool) :
    (InstrumentDilation.embed I)ᴴ * (projector I pick * InstrumentDilation.embed I) =
      ∑ x, if pick x then effect I x else 0 := by
  ext i j : 1
  rw [Matrix.mul_apply, ← (InstrumentDilation.coordinate I).sum_comp]
  let term (u : Fin d) (o : InstrumentDilation.Record I) :=
    star (InstrumentDilation.embed I (InstrumentDilation.coordinate I (u,o)) i) *
      (projector I pick * InstrumentDilation.embed I) (InstrumentDilation.coordinate I (u,o)) j
  change (∑ p : Fin d × InstrumentDilation.Record I, term p.1 p.2) = _
  rw [Fintype.sum_prod_type_right' term,Fintype.sum_option,Fintype.sum_sigma]
  simp only [term,projected_coordinate,InstrumentDilation.embed_coordinate,Option.any_none,Option.any_some,
    Bool.false_eq_true,ite_false,star_zero,zero_mul,Finset.sum_const_zero,zero_add,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro x _
  cases pick x with
  | false => simp
  | true =>
    simp only [ite_true,effect,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]

/-- Implement the chosen event on the same initialized workspace by
running the concrete forward unitary, selecting, and reversing it. -/
def pulledProjector (I : Instrument X d) (pick : X → Bool) : Operator (d * InstrumentDilation.workspace I) :=
  let U : Operator (d * InstrumentDilation.workspace I) := forward I
  Uᴴ * projector I pick * U

theorem pulledProjector_hermitian (I : Instrument X d) (pick : X → Bool) :
    (pulledProjector I pick)ᴴ = pulledProjector I pick := by
  simp [pulledProjector,Matrix.conjTranspose_mul,projector_hermitian,Matrix.mul_assoc]

theorem pulledProjector_idempotent (I : Instrument X d) (pick : X → Bool) :
    pulledProjector I pick * pulledProjector I pick = pulledProjector I pick := by
  let U : Operator (d * InstrumentDilation.workspace I) := forward I
  have inverse : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (forward I).property
  change (Uᴴ * projector I pick * U) * (Uᴴ * projector I pick * U) = _
  calc
    _ = Uᴴ * (projector I pick * (U * Uᴴ) * projector I pick) * U := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [inverse, Matrix.mul_one, projector_idempotent]; rfl

theorem compress_pulledProjector (I : Instrument X d) (pick : X → Bool) :
    (init I)ᴴ * (pulledProjector I pick * init I) = ∑ x, if pick x then effect I x else 0 := by
  let U : Operator (d * InstrumentDilation.workspace I) := forward I
  calc
    _ = (U * init I)ᴴ * (projector I pick * (U * init I)) := by
      simp only [pulledProjector,U,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by rw [show U * init I = _ from forward_initialized I,compress_projector]

/-- The coherent word read preserves each unnormalized branch also on an
entangled input, with all hidden Kraus indices discarded after the read. -/
theorem recover (I : Instrument X d) (x : X) {r : ℕ} (ρ : JointOperator d r) :
    InstrumentDilation.recover I x (InstrumentDilation.apply I ρ) = I.branch x ρ :=
  InstrumentDilation.recover_apply I x ρ

end Instrument

section Native

variable {C : Circuit} {P : BitProtocol} {n : ℕ} {X : Type} [Fintype X]

abbrev Terminal := Bits (P.receiverCoins n) → Transcript → C.Control → Instrument X C.memory

variable (abort : X) (live : Transcript → Bool)

/-- Route the measured report through the actual receiver, keeping the
fixed receiver tape and using the public prefix check at this exchange. -/
def destination (tape : Bits (P.receiverCoins n)) (t : Transcript)
    (report : Option (Message × C.Control)) : Option (Transcript × C.Control) :=
  report.bind fun (m,c) =>
    let next := t ++ [(m,P.reply n tape t m)]
    if live next then some (next,c) else none

/-- Select the next instrument based on the already measured report. -/
def route (T : Terminal (C := C) (P := P) (n := n) (X := X))
    (tape : Bits (P.receiverCoins n)) : Option (Transcript × C.Control) → Instrument X C.memory
  | none => halt abort C.memory
  | some (t,c) => T tape t c

/-- Multiply the native send's Kraus matrices by the appropriate
continuation Kraus matrices. Abort reports take the identity branch. -/
def before (T : Terminal (C := C) (P := P) (n := n) (X := X)) (j : ℕ) :
    Terminal (C := C) (P := P) (n := n) (X := X) := fun tape t c =>
  let I := C.send j t c
  InstrumentComposition.thenBranch I.instrument fun o =>
    route abort T tape (destination live tape t (I.report o))

/-- Compile a finite contiguous segment of the native execution. -/
def beforeSuffix (offset : ℕ) : ℕ → Terminal (C := C) (P := P) (n := n) (X := X) →
    Terminal (C := C) (P := P) (n := n) (X := X)
  | 0, T => T
  | len+1, T => beforeSuffix offset len (before abort live T (offset+len))

variable {abort live}

/-- The terminal instrument needs to match only the outcome effect at each
classical row. Agreement at the level of the full experiment is derived. -/
def Matches (T : Terminal (C := C) (P := P) (n := n) (X := X))
    (B : V19NativeTrial.BornRead (C := C) (P := P) (n := n) (X := X)) : Prop :=
  ∀ tape t c x, effect (T tape t c) x = B.effect tape t c x

theorem route_matches {T : Terminal (C := C) (P := P) (n := n) (X := X)}
    {B : V19NativeTrial.BornRead (C := C) (P := P) (n := n) (X := X)}
    (agree : Matches T B) (abort : X) (tape : Bits (P.receiverCoins n))
    (dest : Option (Transcript × C.Control)) (x : X) :
    effect (route abort T tape dest) x =
      match dest with
      | none => if x = abort then 1 else 0
      | some (t,c) => B.effect tape t c x := by
  cases dest with
  | none => exact effect_halt abort x
  | some tc =>
    obtain ⟨t,c⟩ := tc
    exact agree tape t c x

theorem before_matches {T : Terminal (C := C) (P := P) (n := n) (X := X)}
    {B : V19NativeTrial.BornRead (C := C) (P := P) (n := n) (X := X)}
    (agree : Matches T B) (abort : X) (live : Transcript → Bool) (j : ℕ) :
    Matches (before abort live T j) (B.before abort live j) := by
  intro tape t c x
  rw [before, effect_thenBranch]
  let I := C.send j t c
  change (∑ o, ∑ k, (I.instrument.kraus o k)ᴴ *
      effect (route abort T tape (destination live tape t (I.report o))) x * I.instrument.kraus o k) = _
  unfold V19NativeTrial.BornRead.before
  apply Finset.sum_congr rfl
  intro o _
  apply Finset.sum_congr rfl
  intro k _
  change (I.instrument.kraus o k)ᴴ *
    effect (route abort T tape (destination live tape t (I.report o))) x * I.instrument.kraus o k =
    (I.instrument.kraus o k)ᴴ * (match destination live tape t (I.report o) with
      | none => if x = abort then 1 else 0
      | some (t',c') => B.effect tape t' c' x) * I.instrument.kraus o k
  rw [route_matches agree]

/-- Each effect is the pullback along the exact native reports and the
classical receiver's adaptive routing. -/
theorem beforeSuffix_matches {T : Terminal (C := C) (P := P) (n := n) (X := X)}
    {B : V19NativeTrial.BornRead (C := C) (P := P) (n := n) (X := X)}
    (agree : Matches T B) (abort : X) (live : Transcript → Bool) (offset len : ℕ) :
    Matches (beforeSuffix abort live offset len T) (B.beforeSuffix abort live offset len) := by
  induction len generalizing T B with
  | zero => exact agree
  | succ len ih =>
    exact ih (before_matches agree abort live (offset+len))

/-- The retained outcome's Born atom is the native continuation's full
atom from the same row and posterior, including every abort. -/
theorem beforeSuffix_atom {T : Terminal (C := C) (P := P) (n := n) (X := X)}
    {B : V19NativeTrial.BornRead (C := C) (P := P) (n := n) (X := X)}
    (agree : Matches T B) (abort : X) (live : Transcript → Bool) (offset len : ℕ)
    (p : Position C P n) (x : X) :
    (((B.beforeSuffix abort live offset len).law p) x).toReal =
      OpeningHybrid.born (effect (beforeSuffix abort live offset len T p.tape p.transcript p.control) x)
        p.state.density := by
  rw [beforeSuffix_matches agree abort live offset len p.tape p.transcript p.control x]
  exact (B.beforeSuffix abort live offset len).atom p x

end Native

section PostMask

open V19PublicKey V19PrivateStopping V19KeyInjection V19RecordedRun

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  {C : Circuit} (R : PublicStop.Rule) (n : ℕ)

private abbrev A := V19Grid.schedule I.wire f
private abbrev P := R.protocol (A I f).copies.protocol
private abbrev Word := Option (Bits (F.width n))
variable (i : Fin ((A I f).copies.count n))
private abbrev digest := V19BranchExecution.answerAt (A I f) n i
private abbrev tailStart := digest I f n i + 1
private abbrev tailLen := (P I f R).rounds n - tailStart I f n i

/-- Reply to the saved mask classically, then compile the native digest
exchange and suffix until the terminal word measurement. -/
def postMask (T : Terminal (C := C) (P := P I f R) (n := n) (X := Word (F := F) n))
    (tape : Tape (A I f) n) (t : Transcript) (mask : Message) (c : C.Control) :
    Instrument (Word (F := F) n) C.memory :=
  let continuation := beforeSuffix none (R.valid n) (tailStart I f n i) (tailLen I f R n i) T
  route none (before none (R.valid n) continuation (digest I f n i)) tape
    (destination (C := C) (P := P I f R) (n := n) (R.valid n) tape t (some (mask,c)))

variable (L : V19InstrumentReflection.Implementation C) (negate : Bool) (positive : 1 ≤ n)
  {W : ℕ} (saved : Slots F n W)
  {T : Terminal (C := C) (P := P I f R) (n := n) (X := Word (F := F) n)}

/-- The constructed physical instrument has the exact post-mask outcome
effect on the saved register, including the reply's abort outcome. -/
theorem postMask_effect (agree : Matches T (V19NativeTrial.freshTerminal I f C R n i L negate positive saved))
    (tape : Tape (A I f) n) (t : Transcript) (mask : Message) (c : C.Control) (x : Word (F := F) n) :
    effect (postMask I f R n i T tape t mask c) x =
      V19NativeTrial.postMaskEffect I f R n i L negate positive saved tape t mask c x := by
  let B := V19NativeTrial.afterKey I f R n i L negate positive saved
  let J := before none (R.valid n)
    (beforeSuffix none (R.valid n) (tailStart I f n i) (tailLen I f R n i) T) (digest I f n i)
  have composed : Matches J B :=
    before_matches (beforeSuffix_matches agree none (R.valid n) (tailStart I f n i) (tailLen I f R n i))
      none (R.valid n) (digest I f n i)
  let dest := destination (C := C) (P := P I f R) (n := n) (R.valid n) tape t (some (mask,c))
  change effect (route none J tape dest) x =
    (match dest with
     | none => @ite _ (x = none) (Classical.propDecidable _) 1 0
     | some (t',c') => B.effect tape t' c' x)
  exact route_matches composed none tape dest x

omit saved in
/-- The outcome atoms agree at every actual physical post-mask row. The
only recording premise identifies the digest operation as the native send. -/
theorem postMask_atom {D : Recording C} (tape : Tape (A I f) n) (m : V19OrderedArrival.Saved D)
    (slots : D.Memory → Fin ((A I f).copies.count n) → Slots F n W)
    (agree : Matches T (V19NativeTrial.freshTerminal I f C R n i L negate positive (slots m.emission.memory i)))
    (idle : ∀ p : Row D, emit D (digest I f n i) p =
      ((C.send (digest I f n i) p.transcript p.control).run p.state).map
        (Option.map fun (a,c,s) => ⟨a,c,s,p.memory⟩)) (x : Word (F := F) n) :
    ((V19OrderedFresh.physicalRead I f D R n i slots L negate positive tape (some m)) x).toReal =
      OpeningHybrid.born (effect (postMask I f R n i T tape m.transcript m.emission.digest m.emission.control) x)
        m.emission.state.density := by
  rw [postMask_effect I f R n i L negate positive _ agree]
  exact V19NativeTrial.postMask_atom I f D R n i L negate positive tape m slots idle x

/-- Test any predicate of the measured word by the projector on the same
workspace, with the original unconditioned probabilities of the word atoms. -/
theorem postMask_event {D : Recording C} (tape : Tape (A I f) n) (m : V19OrderedArrival.Saved D)
    (slots : D.Memory → Fin ((A I f).copies.count n) → Slots F n W)
    (agree : Matches T (V19NativeTrial.freshTerminal I f C R n i L negate positive (slots m.emission.memory i)))
    (idle : ∀ p : Row D, emit D (digest I f n i) p =
      ((C.send (digest I f n i) p.transcript p.control).run p.state).map
        (Option.map fun (a,c,s) => ⟨a,c,s,p.memory⟩)) (pick : Word (F := F) n → Bool) :
    let J := postMask I f R n i T tape m.transcript m.emission.digest m.emission.control
    OpeningHybrid.born ((init J)ᴴ * (pulledProjector J pick * init J)) m.emission.state.density =
      ∑ x, if pick x then
        ((V19OrderedFresh.physicalRead I f D R n i slots L negate positive tape (some m)) x).toReal else 0 := by
  dsimp only
  rw [compress_pulledProjector]
  simp only [OpeningHybrid.born,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  cases pick x with
  | false => simp
  | true => exact (postMask_atom I f R n i L negate positive tape m slots agree idle x).symm

end PostMask

section RawTrial

open V19PublicKey V19PrivateStopping V19KeyInjection V19RecordedRun

private theorem memory_positive (C : Circuit) : 0 < C.memory := by
  apply Nat.pos_of_ne_zero
  intro h
  let _ : IsEmpty (Fin C.memory) := ⟨fun j => Nat.not_lt_zero j.val (h ▸ j.isLt)⟩
  have trace_zero : C.initial.density.trace = 0 := by simp [Matrix.trace]
  exact zero_ne_one (trace_zero.symm.trans C.initial.normalized)

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (R : PublicStop.Rule) (n : ℕ) (i : Fin ((A I f).copies.count n))
  (L : V19InstrumentReflection.Implementation C) (negate : Bool) (positive : 1 ≤ n)

private def emptySlots : Slots F n 0 := fun j => Fin.elim0 j

private theorem allow_all : (fun w => decide (w ∉ V19RecordedSecond.savedWords n (emptySlots (F := F) n))) =
    (fun _ => true) := by
  funext w
  simp [V19RecordedSecond.savedWords]

/-- Compile the native terminal reflection, retaining its raw word.
The reported word is independent of any later list-membership test. -/
abbrev nativeTerminal := V19ReadInstrument.native I f C R n i L negate positive ⟨0,memory_positive C⟩

private theorem native_matches : Matches (nativeTerminal I f C R n i L negate positive)
    (V19NativeTrial.freshTerminal I f C R n i L negate positive (emptySlots (F := F) n)) := by
  intro tape t c x
  have h := V19ReadInstrument.screened_effect I f C R n i L negate positive (emptySlots (F := F) n)
    ⟨0,memory_positive C⟩ tape t c x
  erw [allow_all (F := F) n] at h
  exact h

/-- Actual native continuation with no captured-list or target input. -/
abbrev nativePostMask := postMask I f R n i (nativeTerminal I f C R n i L negate positive)

variable {D : Recording C} (tape : Tape (A I f) n) (m : V19OrderedArrival.Saved D)

/-- The native trial's raw outcome law, before applying any predicate to its word. -/
def nativeWordLaw : PMF (Word (F := F) n) :=
  (V19OrderedFresh.unfilteredTerminal I f D R n i tape (some m)).bind
    (V19ForcedCertificate.reflectedWords I f C R n i L negate positive)

private theorem noFilter :
    V19OrderedFresh.physicalRead I f D R n i (fun _ _ => emptySlots (F := F) n) L negate positive tape (some m) =
      nativeWordLaw I f C R n i L negate positive tape m := by
  unfold V19OrderedFresh.physicalRead nativeWordLaw V19ForcedCertificate.freshRead
  simp only [Option.elim_some]
  have idFilter : Option.filter (fun _ : Bits (F.width n) => true) = id := by
    funext w
    cases w <;> rfl
  congr 1
  funext p
  change ((V19ForcedCertificate.reflectedWords I f C R n i L negate positive p).map
    (Option.filter (fun w => decide (w ∉ V19RecordedSecond.savedWords n (emptySlots (F := F) n))))) = _
  rw [allow_all (F := F) n,idFilter,PMF.map_id]

/-- The measured atoms of the raw physical trial are the native word law. -/
theorem native_postMask_atom
    (idle : ∀ p : Row D, emit D (digest I f n i) p =
      ((C.send (digest I f n i) p.transcript p.control).run p.state).map
        (Option.map fun (a,c,s) => ⟨a,c,s,p.memory⟩)) (x : Word (F := F) n) :
    (nativeWordLaw I f C R n i L negate positive tape m x).toReal =
      OpeningHybrid.born (effect (nativePostMask I f C R n i L negate positive tape m.transcript
        m.emission.digest m.emission.control) x) m.emission.state.density := by
  rw [← noFilter I f C R n i L negate positive tape m]
  exact postMask_atom I f R n i L negate positive tape m (fun _ _ => emptySlots (F := F) n)
    (native_matches I f C R n i L negate positive) idle x

/-- Every retained-word event uses the same native forward and reverse
unitaries, irrespective of the selection predicate. -/
theorem native_postMask_event
    (idle : ∀ p : Row D, emit D (digest I f n i) p =
      ((C.send (digest I f n i) p.transcript p.control).run p.state).map
        (Option.map fun (a,c,s) => ⟨a,c,s,p.memory⟩)) (pick : Word (F := F) n → Bool) :
    let J := nativePostMask I f C R n i L negate positive tape m.transcript m.emission.digest m.emission.control
    OpeningHybrid.born ((init J)ᴴ * (pulledProjector J pick * init J)) m.emission.state.density =
      ∑ x, if pick x then (nativeWordLaw I f C R n i L negate positive tape m x).toReal else 0 := by
  rw [← noFilter I f C R n i L negate positive tape m]
  exact postMask_event I f R n i L negate positive tape m (fun _ _ => emptySlots (F := F) n)
    (native_matches I f C R n i L negate positive) idle pick

/-- Freshness can be selected coherently in the raw-word register, with
the same probability as the actual post-mask fresh-word trial. -/
theorem native_postMask_fresh {W : ℕ} (slots : D.Memory → Fin ((A I f).copies.count n) → Slots F n W)
    (idle : ∀ p : Row D, emit D (digest I f n i) p =
      ((C.send (digest I f n i) p.transcript p.control).run p.state).map
        (Option.map fun (a,c,s) => ⟨a,c,s,p.memory⟩)) :
    let J := nativePostMask I f C R n i L negate positive tape m.transcript m.emission.digest m.emission.control
    let pick : Word (F := F) n → Bool := fun x =>
      x.any (fun w => decide (w ∉ V19RecordedSecond.savedWords n (slots m.emission.memory i)))
    OpeningHybrid.born ((init J)ᴴ * (pulledProjector J pick * init J)) m.emission.state.density =
      (V19ForcedCertificate.success
        (V19OrderedFresh.physicalRead I f D R n i slots L negate positive tape (some m))).toReal := by
  dsimp only
  let absent (w : Bits (F.width n)) := decide (w ∉ V19RecordedSecond.savedWords n (slots m.emission.memory i))
  rw [native_postMask_event I f C R n i L negate positive tape m idle (fun out => out.any absent)]
  let law := nativeWordLaw I f C R n i L negate positive tape m
  have filtered : V19OrderedFresh.physicalRead I f D R n i slots L negate positive tape (some m) =
      law.map (Option.filter absent) := by
    unfold V19OrderedFresh.physicalRead law nativeWordLaw
    rw [PMF.map_bind]
    rfl
  rw [filtered,V19ForcedCertificate.success,PMF.map_comp,PMF.map_apply,tsum_fintype,ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro x _
    cases x with
    | none => simp
    | some word => cases h : absent word <;> simp [Function.comp_apply,Option.filter,h,law]
  · intro _ _
    split
    · exact law.apply_ne_top _
    · exact ENNReal.zero_ne_top

end RawTrial

section Guarded

open V19PublicKey V19KeyInjection V19SourceInstrument

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (R : PublicStop.Rule) (n : ℕ) (i : Fin ((A I f).copies.count n))
  (L : V19InstrumentReflection.Implementation C) (negate : Bool) (positive : 1 ≤ n)
  {W T sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
  [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)] [NeZero W]
  {Ω E Z : Type} [Fintype Ω] [Fintype E] [Fintype Z]
  (clock : V19OrderedRecorder.SourceClock (A I f) n) (active : V19PrivateStopping.Active (A I f) n)
  (ops : Fin ((A I f).copies.count n) → Transcript → C.Control →
    SourceStopExecution.Recorder.Operations sites padded C.memory estimates seeds indices fingerprints Image)
  (sourceInitial : Fin ((A I f).copies.count n) → Saved T padded estimates seeds indices fingerprints sites)
  (root : Fin ((A I f).copies.count n) → Transcript → Message → C.Control →
    Saved T padded estimates seeds indices fingerprints sites → RecorderInstrument.Plan Ω E Z C.memory)
  (decode : Z → Option (Bits (F.width n)))

private abbrev guarded := V19SourceAbort.recording (F := F) (W := W) (A I f) n clock active
  ops sourceInitial root decode

/-- On an actual guarded saved row, source and root capture are already
idle at the digest, so the physical word-event identity is unconditional. -/
theorem guarded_postMask_fresh (tape : Tape (A I f) n)
    (m : V19OrderedArrival.Saved (guarded I f C n clock active ops sourceInitial root decode (W := W))) :
    let J := nativePostMask I f C R n i L negate positive tape m.transcript m.emission.digest m.emission.control
    let pick : Word (F := F) n → Bool := fun x =>
      x.any (fun w => decide (w ∉ V19RecordedSecond.savedWords n (m.emission.memory.lists i)))
    OpeningHybrid.born ((init J)ᴴ * (pulledProjector J pick * init J)) m.emission.state.density =
      (V19ForcedCertificate.success (V19OrderedFresh.physicalRead I f
        (guarded I f C n clock active ops sourceInitial root decode (W := W)) R n i
        V19OrderedRecorder.Memory.lists L negate positive tape (some m))).toReal :=
  native_postMask_fresh I f C R n i L negate positive tape m V19OrderedRecorder.Memory.lists
    (V19SourceAbort.emit_at_digest (F := F) (W := W) (A I f) n clock active ops sourceInitial root decode i)

end Guarded

end
end OwfCommit.V19TrialDilation
