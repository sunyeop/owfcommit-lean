import OwfCommit.Binding.NativeSenderOpening
import OwfCommit.Recording.SourceRootReadout
import OwfCommit.Recording.RecorderLinearReplay
import OwfCommit.Recording.Coverage.MarkedMass
import OwfCommit.Recording.HeavySources.HistoryWorkspace

/-! Keep the recorder's workspace across ordinary native sends and the
opening channel. The memory and opening registers may change dimension. -/
namespace OwfCommit.HeavyWorkspaceSender

open ClassicalInteraction Matrix ProverInstruments NativeSenderOpening PrefixExecution
open SourceRootReadout SourceStopExecution
open scoped Classical ComplexOrder ENNReal Kronecker
noncomputable section

private theorem density_injective {d : ℕ} : Function.Injective (State.density (d := d)) := by
  rintro ⟨ρ,hρ,tρ⟩ ⟨σ,hσ,tσ⟩ same
  change ρ = σ at same
  cases same
  rfl

/-- The same spectator register accompanies different native dimensions. -/
structure Layout (size work : ℕ) where
  dim : ℕ
  coordinates : Fin dim ≃ Fin size × Fin work

namespace Layout

variable {d e f w : ℕ} (input : Layout d w) (output : Layout e w)

def product (d w : ℕ) : Layout d w := ⟨d*w,finProdFinEquiv.symm⟩

/-- Tensor a rectangular Kraus matrix with the identity on the workspace. -/
def extend (K : Matrix (Fin e) (Fin d) ℂ) : Matrix (Fin output.dim) (Fin input.dim) ℂ :=
  (K ⊗ₖ (1 : Operator w)).submatrix output.coordinates input.coordinates

theorem extend_adj (K : Matrix (Fin e) (Fin d) ℂ) :
    (extend input output K)ᴴ = extend output input Kᴴ := by
  simp only [extend,Matrix.conjTranspose_submatrix,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]

theorem extend_mul (last : Layout f w) (K : Matrix (Fin f) (Fin e) ℂ) (L : Matrix (Fin e) (Fin d) ℂ) :
    extend input last (K*L) = extend output last K * extend input output L := by
  simp only [extend,Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul,Matrix.one_mul]

theorem extend_sum {α : Type} [Fintype α] (K : α → Matrix (Fin e) (Fin d) ℂ) :
    extend input output (∑ a, K a) = ∑ a, extend input output (K a) := by
  ext i j : 1
  simp [extend,Matrix.sum_apply,Finset.sum_mul]

@[simp] theorem extend_one : extend input input (1 : Operator d) = 1 := by
  rw [extend,Matrix.one_kronecker_one,Matrix.submatrix_one_equiv]

theorem extend_entry (K : Matrix (Fin e) (Fin d) ℂ) (a : Fin e) (b : Fin d) (s t : Fin w) :
    extend input output K (output.coordinates.symm (a,s)) (input.coordinates.symm (b,t)) =
      if s = t then K a b else 0 := by
  simp [extend,Matrix.one_apply,mul_ite]

/-- Trace out only the spectator. Both native indices are retained. -/
def reduce (ρ : Operator input.dim) : Operator d :=
  fun a b => ∑ s, ρ (input.coordinates.symm (a,s)) (input.coordinates.symm (b,s))

theorem reduce_trace (ρ : Operator input.dim) : (input.reduce ρ).trace = ρ.trace := by
  change (∑ i : Fin d, ∑ s : Fin w, ρ (input.coordinates.symm (i,s)) (input.coordinates.symm (i,s))) = ∑ i, ρ i i
  rw [← Fintype.sum_prod_type (fun p : Fin d × Fin w => ρ (input.coordinates.symm p) (input.coordinates.symm p))]
  exact input.coordinates.symm.sum_comp (fun i : Fin input.dim => ρ i i)

theorem reduce_pos (ρ : Operator input.dim) (h : ρ.PosSemidef) : (input.reduce ρ).PosSemidef := by
  have eq : input.reduce ρ = reduced (ρ.submatrix input.coordinates.symm input.coordinates.symm) := by
    ext a b : 1
    simp only [reduce,reduced,Matrix.sum_apply,Matrix.submatrix_apply]
  rw [eq]
  exact reduced_pos _ (h.submatrix _)

theorem reduce_sum {α : Type} [Fintype α] (K : α → Operator input.dim) :
    input.reduce (∑ a, K a) = ∑ a, input.reduce (K a) := by
  ext a b : 1
  simp only [reduce,Matrix.sum_apply]
  exact Finset.sum_comm

theorem reduce_smul (x : ℝ) (ρ : Operator input.dim) : input.reduce (x • ρ) = x • input.reduce ρ := by
  ext a b : 1
  simp only [reduce,Matrix.smul_apply,Finset.smul_sum]

private theorem left_entry (K : Matrix (Fin e) (Fin d) ℂ) (ρ : Operator input.dim)
    (a : Fin e) (s : Fin w) (q : Fin input.dim) :
    (extend input output K * ρ) (output.coordinates.symm (a,s)) q =
      ∑ b : Fin d, K a b * ρ (input.coordinates.symm (b,s)) q := by
  rw [Matrix.mul_apply,← input.coordinates.symm.sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [extend_entry,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem reduce_conjugate (K : Matrix (Fin e) (Fin d) ℂ) (ρ : Operator input.dim) :
    output.reduce (extend input output K * ρ * (extend input output K)ᴴ) = K * input.reduce ρ * Kᴴ := by
  have single (a b : Fin e) (s : Fin w) :
      (extend input output K * ρ * (extend input output K)ᴴ)
          (output.coordinates.symm (a,s)) (output.coordinates.symm (b,s)) =
        ∑ v : Fin d, (∑ u : Fin d,
          K a u * ρ (input.coordinates.symm (u,s)) (input.coordinates.symm (v,s))) * star (K b v) := by
    rw [Matrix.mul_apply,← input.coordinates.symm.sum_comp,Fintype.sum_prod_type]
    simp only [left_entry,Matrix.conjTranspose_apply,extend_entry,apply_ite (star : ℂ → ℂ),star_zero,
      mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  ext a b : 1
  change (∑ s, (extend input output K * ρ * (extend input output K)ᴴ)
    (output.coordinates.symm (a,s)) (output.coordinates.symm (b,s))) = _
  simp only [single,Matrix.mul_apply,Matrix.conjTranspose_apply,reduce,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

theorem reduce_left_mul (K : Operator d) (ρ : Operator input.dim) :
    input.reduce (input.extend input K * ρ) = K * input.reduce ρ := by
  ext a b : 1
  change (∑ s, (input.extend input K * ρ) (input.coordinates.symm (a,s)) (input.coordinates.symm (b,s))) = _
  simp_rw [left_entry]
  simp only [Matrix.mul_apply,reduce,Finset.mul_sum]
  exact Finset.sum_comm (f := fun (s : Fin w) (i : Fin d) =>
    K a i * ρ (input.coordinates.symm (i,s)) (input.coordinates.symm (b,s)))

def reducedState (ρ : State input.dim) : State d :=
  ⟨input.reduce ρ.density,input.reduce_pos _ ρ.positive,(input.reduce_trace _).trans ρ.normalized⟩

private def embed (blank : Fin w) : RewindCircuit.Rect d input.dim :=
  Matrix.of fun u a => if u = input.coordinates.symm (a,blank) then 1 else 0

private theorem embed_isometry (blank : Fin w) : (input.embed blank)ᴴ * input.embed blank = 1 := by
  ext a b : 1
  rw [Matrix.mul_apply,Finset.sum_eq_single (input.coordinates.symm (a,blank))]
  · simp [embed,Matrix.conjTranspose_apply,Matrix.one_apply]
  · intro p _ ne
    simp [embed,Matrix.conjTranspose_apply,ne]
  · simp

def initialized (blank : Fin w) (ρ : State d) : State input.dim :=
  (RecorderLinearReplay.embedMemory (input.embed blank) (input.embed_isometry blank) ⟨true,ρ⟩).state

@[simp] theorem reducedState_initialized (blank : Fin w) (ρ : State d) :
    input.reducedState (input.initialized blank ρ) = ρ := by
  apply density_injective
  ext a b : 1
  change ∑ s, (input.embed blank * ρ.density * (input.embed blank)ᴴ)
    (input.coordinates.symm (a,s)) (input.coordinates.symm (b,s)) = _
  have left (s : Fin w) (p : Fin d) : (input.embed blank * ρ.density) (input.coordinates.symm (a,s)) p =
      if s = blank then ρ.density a p else 0 := by
    rw [Matrix.mul_apply,Finset.sum_eq_single a]
    · simp [embed]
    · intro q _ ne
      simp [embed,Ne.symm ne]
    · simp
  rw [Finset.sum_eq_single blank]
  · rw [Matrix.mul_apply,Finset.sum_eq_single b]
    · rw [left]
      simp [embed,Matrix.conjTranspose_apply]
    · intro q _ ne
      simp [embed,Matrix.conjTranspose_apply,Ne.symm ne]
    · simp
  · intro s _ ne
    simp [Matrix.mul_apply,left,ne]
  · simp

end Layout

section Maps

variable {d e w : ℕ} (input : Layout d w) (output : Layout e w)

/-- Extend a native instrument while retaining its exact finite labels. -/
def instrument {Y : Type} [Fintype Y] (I : Instrument Y d) : Instrument Y input.dim where
  rank := I.rank
  kraus y k := input.extend input (I.kraus y k)
  complete := by
    simp only [Layout.extend_adj,← Layout.extend_mul,← Layout.extend_sum,I.complete,Layout.extend_one]

theorem reduce_branch {Y : Type} [Fintype Y] (I : Instrument Y d) (y : Y) (ρ : Operator input.dim) :
    input.reduce (branchOperator (instrument input I) y ρ) = branchOperator I y (input.reduce ρ) := by
  simp only [branchOperator,instrument]
  change input.reduce (∑ k : Fin (I.rank y), input.extend input (I.kraus y k) * ρ *
    (input.extend input (I.kraus y k))ᴴ) = _
  rw [Layout.reduce_sum]
  exact Finset.sum_congr rfl fun k _ => Layout.reduce_conjugate input input (I.kraus y k) ρ

theorem effect_extend (I : Instrument Bool d) (b : Bool) :
    readEffect (instrument input I) b = input.extend input (readEffect I b) := by
  change (∑ k : Fin (I.rank b), (input.extend input (I.kraus b k))ᴴ * input.extend input (I.kraus b k)) = _
  simp only [Layout.extend_adj,← Layout.extend_mul,← Layout.extend_sum,readEffect]

/-- The native opening preparation keeps every saved workspace register
even if its native output dimension is different from the sender memory. -/
def channel (C : OutputChannel.Channel d e) : OutputChannel.Channel input.dim output.dim where
  rank := C.rank
  kraus k := input.extend output (C.kraus k)
  complete := by
    simp only [Layout.extend_adj,← Layout.extend_mul,← Layout.extend_sum,C.complete,Layout.extend_one]

theorem reduce_channel (C : OutputChannel.Channel d e) (ρ : Operator input.dim) :
    output.reduce ((channel input output C).apply ρ) = C.apply (input.reduce ρ) := by
  simp only [OutputChannel.Channel.apply,channel]
  change output.reduce (∑ k : Fin C.rank, input.extend output (C.kraus k) * ρ *
    (input.extend output (C.kraus k))ᴴ) = _
  rw [Layout.reduce_sum]
  exact Finset.sum_congr rfl fun k _ => Layout.reduce_conjugate input output (C.kraus k) ρ

abbrev action {A : Type} (U : Action A d) : Action A input.dim :=
  ⟨U.outcomes,instrument input U.instrument,U.report⟩

theorem outcomeLaw {A : Type} (U : Action A d) (ρ : State input.dim) :
    (action input U).outcomeLaw ρ = U.outcomeLaw (input.reducedState ρ) := by
  have eq (a : Fin U.outcomes) : (action input U).branch ρ a = branchOperator (instrument input U.instrument) a ρ.density := rfl
  have mass (a : Fin U.outcomes) : (action input U).weight ρ a = U.weight (input.reducedState ρ) a := by
    change ((action input U).branch ρ a).trace.re = (U.branch (input.reducedState ρ) a).trace.re
    rw [← input.reduce_trace ((action input U).branch ρ a),eq,reduce_branch]
    rfl
  ext a
  change ENNReal.ofReal ((action input U).weight ρ a) = ENNReal.ofReal (U.weight (input.reducedState ρ) a)
  exact congrArg ENNReal.ofReal (mass a)

theorem posterior {A : Type} (U : Action A d) (ρ : State input.dim) (a : Fin U.outcomes) :
    input.reducedState ((action input U).posterior ρ a) = U.posterior (input.reducedState ρ) a := by
  have mass := congrArg (fun p : PMF (Fin U.outcomes) => (p a).toReal) (outcomeLaw input U ρ)
  change (ENNReal.ofReal ((action input U).weight ρ a)).toReal =
    (ENNReal.ofReal (U.weight (input.reducedState ρ) a)).toReal at mass
  rw [ENNReal.toReal_ofReal ((action input U).weight_nonneg ρ a),
    ENNReal.toReal_ofReal (U.weight_nonneg (input.reducedState ρ) a)] at mass
  apply density_injective
  change input.reduce (if (action input U).weight ρ a = 0 then ρ.density else
      ((action input U).weight ρ a)⁻¹ • (action input U).branch ρ a) =
    if U.weight (input.reducedState ρ) a = 0 then input.reduce ρ.density else
      (U.weight (input.reducedState ρ) a)⁻¹ • U.branch (input.reducedState ρ) a
  rw [mass]
  split
  · rfl
  · rw [Layout.reduce_smul]
    exact congrArg _ (reduce_branch input U.instrument a ρ.density)

theorem action_run {A : Type} (U : Action A d) (ρ : State input.dim) :
    ((action input U).run ρ).map (Option.map fun (m,c,s) => (m,c,input.reducedState s)) =
      U.run (input.reducedState ρ) := by
  rw [Action.run,Action.run,PMF.map_comp,outcomeLaw]
  apply congrArg (fun k => (U.outcomeLaw (input.reducedState ρ)).map k)
  funext a
  change (((U.report a).map fun (m,c) => (m,c,(action input U).posterior ρ a)).map
    (fun (m,c,s) => (m,c,input.reducedState s))) =
    (U.report a).map (fun (m,c) => (m,c,U.posterior (input.reducedState ρ) a))
  rw [Option.map_map]
  simp only [Function.comp_def,posterior]

end Maps

section Sender

variable (C : Circuit) {w : ℕ} (memory : Layout C.memory w) (opening : Layout C.output w)
  (blank : Fin w)

/-- Extend every physical field of the native sender circuit. Neither
the private control nor the result of a public basis check depends on the
retained workspace. -/
def circuit : Circuit where
  memory := memory.dim
  output := opening.dim
  Control := C.Control
  control := C.control
  initial := memory.initialized blank C.initial
  send j t c := action memory (C.send j t c)
  prepare t c := channel memory opening (C.prepare t c)
  bit t c i := C.bit t c (opening.coordinates i).1
  witness t c i := C.witness t c (opening.coordinates i).1
  distinguish t c := instrument opening (C.distinguish t c)

theorem prepare_reduce (t : Transcript) (c : C.Control) (ρ : State memory.dim) :
    opening.reduce (((circuit C memory opening blank).prepare t c).apply ρ.density) =
      (C.prepare t c).apply (memory.reducedState ρ).density :=
  reduce_channel memory opening (C.prepare t c) ρ.density

theorem distinguish_reduce (t : Transcript) (c : C.Control) (b : Bool) (ρ : Operator opening.dim) :
    opening.reduce (branchOperator ((circuit C memory opening blank).distinguish t c) b ρ) =
      branchOperator (C.distinguish t c) b (opening.reduce ρ) :=
  reduce_branch opening (C.distinguish t c) b ρ

local notation "C₊" => (circuit C memory opening blank)

variable (P : BitProtocol) (n : ℕ) (live : Transcript → Bool)

/-- Forget only the recorder workspace while keeping the actual sender
control, transcript, and receiver tape. -/
def forget (p : Position C₊ P n) : Position C P n :=
  ⟨p.tape,p.transcript,p.control,memory.reducedState p.state⟩

private theorem step_map (j : ℕ) (p : Position C₊ P n) :
    (((process C₊ P n live).step j p).map (Option.map (forget C memory opening blank P n))) =
      (process C P n live).step j (forget C memory opening blank P n p) := by
  let reduceReport : Option (Message × (C.Control × State memory.dim)) → Option (Message × (C.Control × State C.memory)) :=
    Option.map fun (m,c,s) => (m,c,memory.reducedState s)
  let reduceRow := Option.map (forget C memory opening blank P n)
  let liftedReply : Option (Message × (C.Control × State memory.dim)) → Option (Position C₊ P n) :=
    reply C₊ P n live p
  let baseReply : Option (Message × (C.Control × State C.memory)) → Option (Position C P n) :=
    reply C P n live (forget C memory opening blank P n p)
  let send := (action memory (C.send j p.transcript p.control)).run p.state
  have commutes (o : Option (Message × (C.Control × State memory.dim))) :
      reduceRow (liftedReply o) = baseReply (reduceReport o) := by
    rcases o with _ | ⟨m,c,s⟩
    · rfl
    · simp only [liftedReply,baseReply,reduceRow,reduceReport,reply,exchange,forget,Option.map_some]
      by_cases h : live (p.transcript ++ [(m,P.reply n p.tape p.transcript m)]) = true <;> simp [h,forget]
  change (send.map liftedReply).map reduceRow = ((C.send j p.transcript p.control).run (memory.reducedState p.state)).map baseReply
  rw [← action_run memory (C.send j p.transcript p.control) p.state]
  simp only [PMF.map_comp]
  exact congrArg (fun decode => send.map decode) (funext commutes)

/-- The entire ordinary native execution is the partial trace of the
lifted one, with the same abort and measured classical histories. -/
theorem run_map (j : ℕ) :
    (((process C₊ P n live).run j).map (Option.map (forget C memory opening blank P n))) =
      (process C P n live).run j := by
  induction j with
  | zero =>
    simp only [Process.run,process,PMF.map_comp,Function.comp_def,Option.map_some]
    apply congrArg (fun encode => (PMF.uniformOfFintype (Bits (P.receiverCoins n))).map encode)
    funext tape
    simp [start,forget,circuit]
  | succ j ih =>
    rw [Process.run,Process.run,PMF.map_bind,← ih,PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext p
    cases p with
    | none => simp [Process.advance,PMF.pure_map]
    | some p => exact step_map C memory opening blank P n live j p

/-- Both verified opening challenges commute with tracing the retained
workspace, including the challenge that measures the opening bit. -/
theorem local_challenge (p : Position C₊ P n) (b : Bool) :
    opening.reduce ((localTest C₊ P n p).challengeState P n b) =
      (localTest C P n (forget C memory opening blank P n p)).challengeState P n b := by
  ext a z : 1
  let good (i : Fin C.output) := P.verify n p.transcript (C.bit p.transcript p.control i) (C.witness p.transcript p.control i)
  let keep := good a && good z && (!b || (C.bit p.transcript p.control a == C.bit p.transcript p.control z))
  let Q := (C₊.prepare p.transcript p.control).apply p.state.density
  let T := (C.prepare p.transcript p.control).apply (memory.reducedState p.state).density
  have state := congrArg (fun M : Operator C.output => M a z)
    (prepare_reduce C memory opening blank p.transcript p.control p.state)
  have entry (s : Fin w) :
      ((localTest C₊ P n p).challengeState P n b) (opening.coordinates.symm (a,s)) (opening.coordinates.symm (z,s)) =
        if keep then Q (opening.coordinates.symm (a,s)) (opening.coordinates.symm (z,s)) else 0 := by
    simp [OpeningTest.challengeState,localTest,Q,keep,good,circuit]
  change (∑ s, ((localTest C₊ P n p).challengeState P n b)
    (opening.coordinates.symm (a,s)) (opening.coordinates.symm (z,s))) = if keep then T a z else 0
  simp only [entry]
  cases keep
  · simp
  · simpa [Layout.reduce,Q,T] using state

theorem local_score (p : Position C₊ P n) (b : Bool) :
    OpeningMixture.score (localTest C₊ P n p) P n b =
      OpeningMixture.score (localTest C P n (forget C memory opening blank P n p)) P n b := by
  let S : Operator opening.dim := (localTest C₊ P n p).challengeState P n b
  let K := readEffect (C.distinguish p.transcript p.control) true
  change ((readEffect (instrument opening (C.distinguish p.transcript p.control)) true) * S).trace.re = _
  rw [effect_extend,← opening.reduce_trace (opening.extend opening K * S),Layout.reduce_left_mul,
    show opening.reduce S = _ from local_challenge C memory opening blank P n p b]
  rfl

/-- The measured and coherent opening scores of the ordinary native
sender are unchanged when the unused recorder workspace is retained. -/
theorem score (b : Bool) :
    OpeningMixture.score (NativeSenderOpening.test C₊ P n live) P n b =
      OpeningMixture.score (NativeSenderOpening.test C P n live) P n b := by
  rw [NativeSenderOpening.score_test,NativeSenderOpening.score_test]
  let μ := NativeSenderOpening.run C₊ P n live
  let ν := NativeSenderOpening.run C P n live
  let project := Option.map (forget C memory opening blank P n)
  let observe := fun p => OpeningMixture.score (endTest C P n p) P n b
  change MarkedMass.mean μ (index C₊ P n live) (fun p => OpeningMixture.score (endTest C₊ P n p) P n b) =
    MarkedMass.mean ν (index C P n live) observe
  rw [MarkedMass.mean_map μ _ project (run_map C memory opening blank P n live (P.rounds n)).symm]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rcases ((index C₊ P n live) i).val with _ | p
  · rfl
  · exact local_score C memory opening blank P n p b

end Sender

section RetainedRecorder

open RetainedWorkspace
open private OwfCommit.HeavyHistoryWorkspace.dataOrder OwfCommit.HeavyHistoryWorkspace.initialEmbed
  OwfCommit.HeavyHistoryWorkspace.initialCoord from OwfCommit.Recording.HeavySources.HistoryWorkspace

variable {X : Type} [Fintype X] {d : ℕ} (J : Instrument X d) (W r : ℕ)

abbrev retainedCount := Fintype.card ((Fin W → Work J) × Fin r)

/-- The sender uses the recorder's actual native ordering without a
fresh re-encoding or an assumption that two register dimensions agree. -/
def retainedLayout : Layout d (retainedCount J W r) :=
  ⟨dim J W r,OwfCommit.HeavyHistoryWorkspace.dataOrder J W r⟩

def retainedBlank (reference : Fin r) : Fin (retainedCount J W r) :=
  Fintype.equivFin ((Fin W → Work J) × Fin r) (fun _ => InstrumentDilation.blank J,reference)

theorem retained_initialized (reference : Fin r) (ρ : State d) :
    (retainedLayout J W r).initialized (retainedBlank J W r reference) ρ =
      (HeavyHistoryWorkspace.initialized J W r reference ρ).state := by
  apply density_injective
  have embed : (retainedLayout J W r).embed (retainedBlank J W r reference) =
      OwfCommit.HeavyHistoryWorkspace.initialEmbed J W r reference := by
    have coord (a : Fin d) : (retainedLayout J W r).coordinates.symm (a,retainedBlank J W r reference) =
        OwfCommit.HeavyHistoryWorkspace.initialCoord J W r reference a := by
      apply (retainedLayout J W r).coordinates.injective
      rw [Equiv.apply_symm_apply]
      let pack := Fintype.equivFin (Register J W r)
      change (a,retainedBlank J W r reference) =
        (Equiv.prodCongr (Equiv.refl (Fin d)) (Fintype.equivFin ((Fin W → Work J) × Fin r)))
          (pack.symm (pack (a,fun _ => InstrumentDilation.blank J,reference)))
      rw [Equiv.symm_apply_apply]
      rfl
    unfold Layout.embed OwfCommit.HeavyHistoryWorkspace.initialEmbed
    apply congrArg (Matrix.of : (Fin (dim J W r) → Fin d → ℂ) → _)
    funext p a
    rw [coord a]
    by_cases h : p = OwfCommit.HeavyHistoryWorkspace.initialCoord J W r reference a
    · simp [h]; rfl
    · simp [h]; exact h
  change (retainedLayout J W r).embed (retainedBlank J W r reference) * ρ.density *
    ((retainedLayout J W r).embed (retainedBlank J W r reference))ᴴ =
      OwfCommit.HeavyHistoryWorkspace.initialEmbed J W r reference * ρ.density *
      (OwfCommit.HeavyHistoryWorkspace.initialEmbed J W r reference)ᴴ
  rw [embed]
  rfl

variable (C : Circuit)

def retainedCircuit (J : Instrument X C.memory) (W r : ℕ) (reference : Fin r) : Circuit :=
  circuit C (retainedLayout J W r) (Layout.product C.output (retainedCount J W r)) (retainedBlank J W r reference)

theorem retainedCircuit_initial (J : Instrument X C.memory) (W r : ℕ) (reference : Fin r) :
    (retainedCircuit C J W r reference).initial =
      (HeavyHistoryWorkspace.initialized J W r reference C.initial).state :=
  retained_initialized J W r reference C.initial

end RetainedRecorder

end
end OwfCommit.HeavyWorkspaceSender
