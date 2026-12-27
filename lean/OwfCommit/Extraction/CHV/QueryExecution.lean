import OwfCommit.Extraction.CHV.CoherentRow
import OwfCommit.Extraction.CHV.OutputOracle

/-! Query execution for the native CHV sender. A common workspace preserves
the particular native unitaries (including their adjoints), so the row
register can be mixed coherently. The honest tail and last call are native
programs on the reached sender register. -/
namespace OwfCommit.CHVQueryExecution

open ClassicalInteraction InteractiveHashing Matrix NativeSenderOpening ProverInstruments
open HeavyParentInstrument RewindCircuit
open scoped Classical Kronecker
noncomputable section

private def includeBasis {A B : Type} [DecidableEq B] (e : A ↪ B) : Matrix B A ℂ :=
  fun b a => if b = e a then 1 else 0

private theorem include_isometry {A B : Type} [Fintype B] [DecidableEq A] [DecidableEq B] (e : A ↪ B) :
    (includeBasis e)ᴴ * includeBasis e = 1 := by
  ext i j : 1
  rw [mul_apply,Finset.sum_eq_single_of_mem (e i) (Finset.mem_univ _)]
  · simp [includeBasis,Matrix.one_apply,e.injective.eq_iff]
  · intro b _ ne
    simp [includeBasis,ne]

private def extendGate {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (e : A ↪ B)
    (U : Matrix A A ℂ) : Matrix B B ℂ :=
  includeBasis e * U * (includeBasis e)ᴴ + (1 - includeBasis e * (includeBasis e)ᴴ)

private theorem extendGate_apply {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (e : A ↪ B)
    (U : Matrix A A ℂ) : extendGate e U * includeBasis e = includeBasis e * U := by
  let E := includeBasis e
  have h : Eᴴ * E = 1 := include_isometry e
  change (E * U * Eᴴ + (1 - E * Eᴴ)) * E = _
  rw [Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc (E * U),h,Matrix.mul_one,
    Matrix.mul_assoc E,h,Matrix.mul_one,sub_self,add_zero]

private theorem extendGate_star {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (e : A ↪ B) (U : Matrix A A ℂ) :
    (extendGate e U)ᴴ = extendGate e Uᴴ := by
  simp [extendGate,Matrix.conjTranspose_mul,Matrix.mul_assoc]

private theorem extendGate_unitary {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (e : A ↪ B)
    (U : Matrix A A ℂ) (hU : Uᴴ * U = 1) : (extendGate e U)ᴴ * extendGate e U = 1 := by
  rw [extendGate_star]
  let E := includeBasis e
  have acted : extendGate e Uᴴ * E = E * Uᴴ := extendGate_apply e Uᴴ
  change extendGate e Uᴴ * (E * U * Eᴴ + (1 - E * Eᴴ)) = 1
  calc
    _ = (extendGate e Uᴴ * E) * U * Eᴴ + (extendGate e Uᴴ - (extendGate e Uᴴ * E) * Eᴴ) := by
      simp only [Matrix.mul_add,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc]
    _ = 1 := by
      rw [acted,Matrix.mul_assoc E _ U,hU,Matrix.mul_one,extendGate]
      abel

section Queries

variable {Y Q : Type} [Fintype Y] {d : ℕ} (P : Y → Program (Option (Bool × Q)) d)

/-- All rows share one blank and have disjoint retained record coordinates.
The first factor of the sender register is unchanged by this padding. -/
abbrev Workspace := Option (Σ y : Y, Σ o : (P y).Path, Fin ((P y).instrument.rank o))

abbrev Sender := Fin d × Workspace P

private def placeRecord (y : Y) : InstrumentDilation.Record (P y).instrument ↪ Workspace P where
  toFun := Option.map (fun a => ⟨y,a⟩)
  inj' := by
    intro a b same
    cases a <;> cases b <;> simp_all

def place (y : Y) : Fin (d * InstrumentDilation.workspace (P y).instrument) ↪ Sender P :=
  (InstrumentDilation.coordinate (P y).instrument).symm.toEmbedding.trans
    ((Function.Embedding.refl (Fin d)).prodMap (placeRecord P y))

def origin : Matrix (Sender P) (Fin d) ℂ := includeBasis ⟨fun a => (a,none),fun _ _ h => congrArg Prod.fst h⟩

def gate (y : Y) : Matrix (Sender P) (Sender P) ℂ :=
  extendGate (place P y) (CHVInstrumentReflection.gate (P y).instrument : Operator _)

theorem gate_gram (y : Y) : (gate P y)ᴴ * gate P y = 1 := by
  unfold gate
  apply extendGate_unitary
  exact Matrix.mem_unitaryGroup_iff'.mp (CHVInstrumentReflection.gate (P y).instrument).property

theorem gate_cogram (y : Y) : gate P y * (gate P y)ᴴ = 1 := by
  let U : Operator (d * InstrumentDilation.workspace (P y).instrument) :=
    ↑(CHVInstrumentReflection.gate (P y).instrument)
  have h : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (CHVInstrumentReflection.gate (P y).instrument).property
  have h' : (Uᴴ)ᴴ * Uᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose,h]
  have equal := extendGate_unitary (place P y) Uᴴ h'
  rw [extendGate_star,Matrix.conjTranspose_conjTranspose] at equal
  simpa only [gate,extendGate_star] using equal

/-- The exact supplied unitary is used on every native coordinate, without
rechoosing its completion on nonblank inputs. -/
theorem gate_native (y : Y) :
    (gate P y : Matrix (Sender P) (Sender P) ℂ) * includeBasis (place P y) =
      includeBasis (place P y) * (CHVInstrumentReflection.gate (P y).instrument : Operator _) :=
  extendGate_apply _ _

theorem reverse_native (y : Y) :
    (gate P y : Matrix (Sender P) (Sender P) ℂ)ᴴ * includeBasis (place P y) =
      includeBasis (place P y) * (CHVInstrumentReflection.gate (P y).instrument : Operator _)ᴴ := by
  change (extendGate (place P y) _)ᴴ * includeBasis (place P y) = _
  rw [extendGate_star,extendGate_apply]

omit [Fintype Y] in
theorem place_blank (y : Y) :
    includeBasis (place P y) * InstrumentDilation.zeroEmbedding d
      (InstrumentDilation.blank (P y).instrument) = origin P := by
  let I := (P y).instrument
  ext a j : 1
  let b := InstrumentDilation.coordinate I (j,none)
  have locate : place P y b = (j,none) := by
    change ((Function.Embedding.refl (Fin d)).prodMap (placeRecord P y))
      ((InstrumentDilation.coordinate I).symm b) = (j,none)
    rw [show (InstrumentDilation.coordinate I).symm b = (j,none) from
      (InstrumentDilation.coordinate I).symm_apply_apply (j,none)]
    rfl
  have column (i : Fin (d * InstrumentDilation.workspace I)) :
      InstrumentDilation.zeroEmbedding d (InstrumentDilation.blank I) i j = if i = b then 1 else 0 := rfl
  change (∑ i : Fin (d * InstrumentDilation.workspace I), includeBasis (place P y) a i *
    InstrumentDilation.zeroEmbedding d (InstrumentDilation.blank I) i j) = origin P a j
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
  · rw [column,ite_eq_left rfl,mul_one]
    simp only [includeBasis,origin,locate]
    rfl
  · intro i _ ne
    rw [column,ite_eq_right ne,mul_zero]

theorem gate_initialized (y : Y) :
    (gate P y : Matrix (Sender P) (Sender P) ℂ) * origin P =
      includeBasis (place P y) * InstrumentDilation.embed (P y).instrument := by
  rw [← place_blank P y, ← Matrix.mul_assoc, gate_native, Matrix.mul_assoc,
    CHVInstrumentReflection.initialized]

/-- The invalid path is retained as a separate tag. Only the scratch bit
read by the binary CHV phase test is totalized, using false on invalid data. -/
def outcome : Workspace P → Option (Bool × Q)
  | none => none
  | some ⟨y,o,_⟩ => (P y).report o

def replyBit (a : Sender P) : Bool := ((outcome P a.2).map Prod.fst).getD false

omit [Fintype Y] in
@[simp] theorem replyBit_record (i : Fin d) (y : Y) (a : (P y).Path)
    (k : Fin ((P y).instrument.rank a)) :
    replyBit P (i,some ⟨y,a,k⟩) = (((P y).report a).map Prod.fst).getD false := rfl

/-- A single coherent call on a true tensor layout: all rows can be mixed
while they retain the same sender register. -/
def controlledGate : Matrix (Sender P × Y) (Sender P × Y) ℂ := blockDiagonal (gate P)

theorem controlledGate_gram : (controlledGate P)ᴴ * controlledGate P = 1 := by
  rw [controlledGate,blockDiagonal_conjTranspose, ← blockDiagonal_mul]
  simp only [gate_gram]
  exact blockDiagonal_one

theorem controlledGate_cogram : controlledGate P * (controlledGate P)ᴴ = 1 := by
  rw [controlledGate,blockDiagonal_conjTranspose, ← blockDiagonal_mul]
  simp only [gate_cogram]
  exact blockDiagonal_one

/-- Diagonal response test in the actual readout register. For an oriented
CHV test `wanted` contains row parity and any extra mixture coin. -/
def phase (wanted : Y → Bool) : Matrix (Sender P × Y) (Sender P × Y) ℂ :=
  Matrix.diagonal fun z => if replyBit P z.1 = wanted z.2 then 1 else -1

omit [Fintype Y] in
theorem phase_hermitian (wanted : Y → Bool) : (phase P wanted)ᴴ = phase P wanted := by
  rw [phase,Matrix.diagonal_conjTranspose]
  congr 1
  funext a
  by_cases h : replyBit P a.1 = wanted a.2 <;> simp [h]

theorem phase_square (wanted : Y → Bool) : phase P wanted * phase P wanted = 1 := by
  rw [phase, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext a
  split <;> simp

/-- Lower a CHV response reflection to the actual sender forward, a
diagonal phase, and the adjoint of that same forward. -/
def reflection (wanted : Y → Bool) : Matrix (Sender P × Y) (Sender P × Y) ℂ :=
  let U : Matrix (Sender P × Y) (Sender P × Y) ℂ := controlledGate P
  Uᴴ * phase P wanted * U

theorem reflection_hermitian (wanted : Y → Bool) : (reflection P wanted)ᴴ = reflection P wanted := by
  simp only [reflection,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    phase_hermitian,Matrix.mul_assoc]

theorem reflection_square (wanted : Y → Bool) : reflection P wanted * reflection P wanted = 1 := by
  let U : Matrix (Sender P × Y) (Sender P × Y) ℂ := controlledGate P
  have right : U * Uᴴ = 1 := controlledGate_cogram P
  have left : Uᴴ * U = 1 := controlledGate_gram P
  change (Uᴴ * phase P wanted * U) * (Uᴴ * phase P wanted * U) = 1
  calc
    _ = Uᴴ * (phase P wanted * (U * Uᴴ) * phase P wanted) * U := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [right,Matrix.mul_one,phase_square,Matrix.mul_one,left]

/-- An auditable oracle word. Public row-register operations cannot act
on sender data. Every sender query is the same gate or its adjoint. -/
inductive Query (Y : Type)
  | forward
  | reverse
  | sign (wanted : Y → Bool)
  | rows (operation : Matrix Y Y ℂ)

def evalQuery : Query Y → Matrix (Sender P × Y) (Sender P × Y) ℂ
  | .forward => controlledGate P
  | .reverse => (controlledGate P : Matrix (Sender P × Y) (Sender P × Y) ℂ)ᴴ
  | .sign wanted => phase P wanted
  | .rows operation => (1 : Matrix (Sender P) (Sender P) ℂ) ⊗ₖ operation

def evalWord : List (Query Y) → Matrix (Sender P × Y) (Sender P × Y) ℂ
  | [] => 1
  | g :: tail => evalWord tail * evalQuery P g

theorem evalWord_reflect (wanted : Y → Bool) :
    evalWord P [.forward,.sign wanted,.reverse] = reflection P wanted := by
  simp only [evalWord,evalQuery,Matrix.one_mul,reflection]

/-- Fourier conjugation has exactly one sender query and one adjoint.
The Fourier transform and its inverse act only on the row register. -/
theorem evalWord_fourier (F : Matrix Y Y ℂ) (wanted : Y → Bool) :
    evalWord P [.rows Fᴴ,.forward,.sign wanted,.reverse,.rows F] =
      let K := (1 : Matrix (Sender P) (Sender P) ℂ) ⊗ₖ F
      K * reflection P wanted * Kᴴ := by
  simp only [evalWord,evalQuery,Matrix.one_mul,reflection,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,Matrix.mul_assoc]

abbrev CoinSpace := (Sender P × Y) × Bool

/-- The mixture coin is a separate register and is untouched by the
sender query. Its only role here is to flip the expected response. -/
def coinGate : Matrix (CoinSpace P) (CoinSpace P) ℂ :=
  controlledGate P ⊗ₖ (1 : Matrix Bool Bool ℂ)

def coinMark (wanted : Y → Bool) : Matrix (CoinSpace P) (CoinSpace P) ℂ :=
  Matrix.diagonal fun a => if replyBit P a.1.1 = xor (wanted a.1.2) a.2 then 1 else 0

def rewindProjector (wanted : Y → Bool) : Matrix (CoinSpace P) (CoinSpace P) ℂ :=
  (coinGate P)ᴴ * coinMark P wanted * coinGate P

theorem rewindProjector_idempotent (wanted : Y → Bool) :
    rewindProjector P wanted * rewindProjector P wanted = rewindProjector P wanted := by
  have unit : coinGate P * (coinGate P)ᴴ = 1 := by
    rw [coinGate,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,controlledGate_cogram,Matrix.one_mul,Matrix.one_kronecker_one]
    ext a b : 1
    by_cases h : a = b <;> simp [Matrix.one_apply,h]
  have idem : coinMark P wanted * coinMark P wanted = coinMark P wanted := by
    unfold coinMark
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext a
    split <;> simp
  unfold rewindProjector
  calc
    _ = (coinGate P)ᴴ * (coinMark P wanted * (coinGate P * (coinGate P)ᴴ) * coinMark P wanted) *
      coinGate P := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [unit,Matrix.mul_one,idem]

end Queries

section Native

open CHVCoherentRow CHVWireOracle

variable (C : Circuit) (live : Transcript → Bool)

/-- Instantiate the shared gate with the original two native sends, for
every history and next triangular receiver suffix. -/
abbrev nativeQuery {H : Type} [Fintype H] (offset pos width : ℕ) (q : H → Coordinate C) :=
  controlledGate (historyProgram C live offset pos width q)

/-- The CHV signed row operator uses `S† (P₀-P₁) S`; set `wanted` to
the parity predicate for the target-dependent version. -/
abbrev nativeReflection {H : Type} [Fintype H] (offset pos width : ℕ)
    (q : H → Coordinate C) (wanted : H × Bits width → Bool) :=
  reflection (historyProgram C live offset pos width q) wanted

def parityTarget {H : Type} {width : ℕ} (target : H → Bits (width+1))
    (query : H × Bits width) : Bool :=
  InteractiveHashing.innerProduct (InteractiveHashing.cons true query.2) (target query.1)

/-- The marked subspace used by CHV Rewind at a native triangular node. -/
abbrev nativeRewindProjector {H : Type} [Fintype H] (offset pos width : ℕ)
    (q : H → Coordinate C) (target : H → Bits (width+1)) :=
  rewindProjector (historyProgram C live offset pos width q) (parityTarget target)

def walsh (width : ℕ) : Matrix (Bits width) (Bits width) ℂ := fun t row =>
  ((Real.sqrt (Fintype.card (Bits width)) : ℝ) : ℂ)⁻¹ *
    if InteractiveHashing.innerProduct t row then -1 else 1

/-- The recording query uses the row Fourier transform at the current
history, leaving the history and private sender register unchanged. -/
abbrev nativeFourier {H : Type} [Fintype H] (offset pos width : ℕ)
    (q : H → Coordinate C) :=
  evalWord (historyProgram C live offset pos width q)
    [.rows ((1 : Matrix H H ℂ) ⊗ₖ walsh width)ᴴ,.forward,.sign (fun _ => false),.reverse,
     .rows ((1 : Matrix H H ℂ) ⊗ₖ walsh width)]

end Native

section Tail

open CHVWireOracle
open private OwfCommit.CHVSourceInput.run_continue from OwfCommit.Extraction.CHV.SourceInput

/-- A prefix row has the final output width plus the number of tail
pivots. Preserve exactly those rows when appending the fresh tail. -/
def appendTail (β k : ℕ) : (α : ℕ) → PublicTranscript α (k+β) → PublicTranscript β k →
    PublicTranscript (β+α) k
  | 0, _, t => t
  | α+1, ((row,bit),p),t =>
    (((by change Bits (k+(β+α)); rw [← Nat.add_assoc]; exact row),bit),appendTail β k α p t)

variable (C : Circuit) (live : Transcript → Bool) (offset α β k : ℕ) {A : Type}
  (last : PublicTranscript (β+α) k → Coordinate C → Program (Option A) C.memory)

/-- The reached transcript and sender control choose the honest tail.
Each live tail report makes exactly one last call on its actual posterior. -/
def finish : Option (PublicTranscript α (k+β) × Coordinate C) → Program (Option A) C.memory
  | none => Program.pure none C.memory
  | some (p,q) => (honest C live offset β k α q).continueWith fun out =>
      out.elim (Program.pure none C.memory) fun (tail,q') => last (appendTail β k α p tail) q'

theorem finish_abort (ρ : State C.memory) :
    CHVJointOracle.labels (finish C live offset α β k last none) ρ = PMF.pure none := by
  simp [finish,CHVJointOracle.labels,PMF.pure_map]

theorem finish_law (p : PublicTranscript α (k+β)) (q : Coordinate C) (ρ : State C.memory) :
    CHVJointOracle.labels (finish C live offset α β k last (some (p,q))) ρ =
      ((CausalIH.wireSender C live offset).run β k α (q.1,q.2,ρ)).bind fun
        | none => PMF.pure none
        | some (tail,(t,c,σ)) => CHVJointOracle.labels (last (appendTail β k α p tail) (t,c)) σ := by
  rw [finish,CHVJointOracle.labels,OwfCommit.CHVSourceInput.run_continue,← honest_law,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext out
  rcases out with ⟨_ | ⟨tail,q'⟩,σ⟩
  · simp [attach,PMF.pure_map]
  · rfl

/-- A fine branch of any realized rewound prefix may be passed directly
to the fresh tail and last call, retaining any untouched reference. -/
theorem finish_prefix_branch
    (pre : Program (Option (PublicTranscript α (k+β) × Coordinate C)) C.memory)
    {r : ℕ} (ρ : JointOperator C.memory r) (a : pre.Path)
    (b : (finish C live offset α β k last (pre.report a)).Path) :
    let J := (pre.continueWith (finish C live offset α β k last)).instrument
    InstrumentDilation.recover J ⟨a,b⟩ (InstrumentDilation.apply J ρ) =
      (finish C live offset α β k last (pre.report a)).instrument.branch b
        (pre.instrument.branch a ρ) := by
  let next := fun a => (finish C live offset α β k last (pre.report a)).instrument
  exact (InstrumentDilation.recover_apply (keepDependent pre.instrument next) ⟨a,b⟩ ρ).trans
    (keepDependent_branch pre.instrument next ρ a b)

end Tail

section Selected

open NativeIHSource PublicHashKey OperationalPooledCHV PrivateStopping
open private OwfCommit.HeavyCapturedCut.recording from OwfCommit.Recording.HeavySources.CapturedCut
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (context : PMF (Fin contexts))

local notation "Q₀" => X.recorder
local notation "N₀" => (Q₀).circuit
local notation "D₀" => (OwfCommit.HeavyCapturedCut.recording I f N₀ n normal
  (Q₀).ops (Q₀).initial (Q₀).base (W := (Q₀).W) c)
local notation "P₀" => (OperationalPooledCHV.program X c j context)
local notation "valid₀" => ((ExchangeGrammar.rule I.wire f).valid n)
local notation "rounds₀" => (TreeSourceExtraction.pivots n (d n))
local notation "width₀" => (ThresholdParameters.output n 0)

local instance : Nonempty (Fin (TreeSourceExtraction.fingerprints (d n) b).experiment.seeds) :=
  ⟨⟨0,by change 0 < 2 ^ TreeSourceExtraction.fingerprintBits (d n) b; positivity⟩⟩

private abbrev Control := Fin contexts × Choice (Q₀).T (ProtectedMiss.sitesAt I f n) (Q₀).padded
private abbrev Memory := (D₀).Memory

private abbrev Report := NativePairReadout.Readouts (Θ := Fin contexts) (m := rounds₀) (k := width₀)
  (d := (N₀).memory) (seeds := 2 ^ TreeSourceExtraction.fingerprintBits (d n) b)
  (indices := ProtectedMiss.indicesAt n) (fingerprints := 2^b)

abbrev selectedQuery (control : Control (contexts := contexts) X) {H : Type} [Fintype H] (pos width : ℕ)
    (q : H → CHVWireOracle.Coordinate N₀) :=
  nativeQuery N₀ valid₀ (CHVWireOracle.selectedOffset X c j control.2) pos width q

private def completeTranscript {m n k : ℕ} (eq : m = n) (τ : PublicTranscript m k) : PublicTranscript n k :=
  eq ▸ τ

/-- Run the independent honest tail at the selected source clock, then
pass the reached transcript and register to the original pair oracle. -/
def selectedFinish (control : Control (contexts := contexts) X) {α β : ℕ}
    (rounds : β+α = TreeSourceExtraction.pivots n (d n)) (memory : Memory X c) :
    Option (PublicTranscript α (width₀+β) × CHVWireOracle.Coordinate N₀) →
    Program (Option (Report (contexts := contexts) X)) (N₀).memory :=
  finish N₀ valid₀ (CHVWireOracle.selectedOffset X c j control.2) α β width₀
    (fun τ q => CHVOutputOracle.pairedProgram X c j context control (completeTranscript rounds τ)
      memory (some q))

/-- The final call in the selected source execution makes its actual
completion and native two-opening observation on each reached state. -/
theorem selectedFinish_law (control : Control (contexts := contexts) X) {α β : ℕ}
    (rounds : β+α = TreeSourceExtraction.pivots n (d n)) (memory : Memory X c)
    (p : PublicTranscript α (width₀+β))
    (q : CHVWireOracle.Coordinate N₀) (ρ : State (N₀).memory) :
    CHVJointOracle.labels (selectedFinish X c j context control rounds memory (some (p,q))) ρ =
      ((CausalIH.wireSender N₀ valid₀ (CHVWireOracle.selectedOffset X c j control.2)).run
        β width₀ α (q.1,q.2,ρ)).bind fun
        | none => PMF.pure none
        | some (tail,(t,c',σ)) =>
          let τ := completeTranscript rounds (appendTail β width₀ α p tail)
          ((P₀).complete control.1 control.2 τ ⟨t,c',σ,memory⟩).bind (fun
            | none => PMF.pure none
            | some B => NativePairReadout.readReady P₀ control τ B) := by
  rw [selectedFinish,finish_law]
  apply congrArg (PMF.bind _)
  funext out
  rcases out with _ | ⟨tail,t,c',σ⟩
  · rfl
  · exact CHVOutputOracle.paired_law X c j context control
      (completeTranscript rounds (appendTail β width₀ α p tail)) memory (t,c') σ

end Selected

end
end OwfCommit.CHVQueryExecution
