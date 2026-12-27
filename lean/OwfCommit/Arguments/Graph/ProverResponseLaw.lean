import OwfCommit.Arguments.Soundness.SelectedWire
import OwfCommit.Arguments.Graph.ProverInstruments
import OwfCommit.Quantum.InstrumentDilation

/-!
# The prover's response distribution after round selection

The selected prefix determines the transcript and retained memory. For either challenge,
measuring the dilated responses and averaging over the original prefix distribution
reproduces the packet probabilities, including aborts and fallback responses.
-/
namespace OwfCommit.ProverResponseLaw

open HamiltonianProtocol ArgumentReduction RelationExecution GraphInteraction PrefixExecution
open SequentialSoundness ProverInstruments ClassicalInteraction Matrix
open scoped ComplexOrder ENNReal

noncomputable section

/-- Classical side information and surviving memory just before the external
challenge. The fallback tapes are drawn before that challenge. An abort
after a selected live prefix is kept as its own outcome. -/
inductive Prepared (σ : Type) (P : BitProtocol) (n : ℕ)
  | fallback (G : GraphInstance) (π : Relabeling G.vertices)
      (s : Edge G.vertices → Bits (P.senderCoins n))
      (r : Edge G.vertices → Bits (P.receiverCoins n))
  | abort (G : GraphInstance)
  | live (statement : Message) (G : GraphInstance) (round : ℕ)
      (transcripts : Commitments G.vertices) (memory : σ)

def fallbackBefore {σ} (P : BitProtocol) (n : ℕ) (G : GraphInstance) :
    PMF (Prepared σ P n) :=
  (PMF.uniformOfFintype (Edge G.vertices → Bits (P.senderCoins n))).bind fun s =>
    (PMF.uniformOfFintype (Edge G.vertices → Bits (P.receiverCoins n))).map fun r =>
      .fallback G (Equiv.refl _) s r

def liveBefore {σ} (P : BitProtocol) (n : ℕ) (x : Message) (G : GraphInstance)
    (A : Prover σ G.vertices) (j : ℕ) (s : σ) : PMF (Prepared σ P n) :=
  (A.commit P n j s).map fun
    | none => .abort G
    | some (t, next) => .live x G j t next

def before {K R} (U : Family R) (D : WitnessPreservingReduction K R)
    (A : U.Program) (P : BitProtocol) (n : ℕ) :
    PMF (Prepared (U.machines.Memory A n) P n) :=
  (U.generate A n).bind fun s =>
    let G := D.target n s.statement
    SelectedWire.select (U.machines.sampleRun D WireSoundness.verifier A P n s)
      (fallbackBefore P n G)
      (fun j st => liveBefore P n s.statement G (U.machines.prover A P n s.statement G) j st)
      (logSquaredRounds n)

private theorem select_bind {σ α β : Type} (F : Process σ) (failed : PMF α)
    (live : ℕ → σ → PMF α) (f : α → PMF β) (k : ℕ) :
    (SelectedWire.select F failed live k).bind f =
      SelectedWire.select F (failed.bind f) (fun j s => (live j s).bind f) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [SelectedWire.select, PMF.bind_bind]
    congr 1
    funext coin
    cases coin
    · exact ih
    · simp only [ite_true, PMF.bind_bind]
      congr 1
      funext prior
      cases prior <;> rfl

/-- Measure the response report of a local instrument. The next-round
classical control and posterior are irrelevant to this packet. -/
structure Response where
  dim : ℕ
  state : State dim
  action : Action Unit dim
  graph : GraphInstance
  transcripts : Commitments graph.vertices

namespace Response

def packet (L : Response) (i : Fin L.action.outcomes) : SelectedWire.Packet :=
  ⟨L.graph, L.transcripts, (L.action.report i).elim [] Prod.fst⟩

def law (L : Response) : PMF SelectedWire.Packet :=
  (L.action.outcomeLaw L.state).map L.packet

private def scalarState : State 1 where
  density := 1
  positive := Matrix.PosSemidef.one
  normalized := by simp

private def deterministic (word : Message) : Action Unit 1 where
  outcomes := 1
  instrument := {
    rank _ := 1
    kraus _ _ := 1
    complete := by simp }
  report _ := some (word, ())

def constant (G : GraphInstance) (t : Commitments G.vertices) (word : Message) : Response :=
  ⟨1, scalarState, deterministic word, G, t⟩

theorem constant_law (G : GraphInstance) (t : Commitments G.vertices) (word : Message) :
    (constant G t word).law = PMF.pure ⟨G, t, word⟩ := by
  change ((deterministic word).outcomeLaw scalarState).map
    (Function.const _ (⟨G, t, word⟩ : SelectedWire.Packet)) = _
  exact PMF.map_const _ _

end Response

private def eraseControl {C d} (I : Action C d) : Action Unit d where
  outcomes := I.outcomes
  instrument := I.instrument
  report i := (I.report i).map fun p => (p.1, ())

def Prepared.quantum {C P n} : Prepared ((d : ℕ) × (C × State d)) P n → (d : ℕ) × State d
  | .fallback .. => ⟨1, Response.scalarState⟩
  | .abort .. => ⟨1, Response.scalarState⟩
  | .live _ _ _ _ s => ⟨s.1, s.2.2⟩

def Prepared.graph {σ P n} : Prepared σ P n → GraphInstance
  | .fallback G .. | .abort G | .live _ G .. => G

def Prepared.transcripts {σ P n} (x : Prepared σ P n) : Commitments x.graph.vertices :=
  match x with
  | .fallback G π s r => honestCommit P n G.graph π s r
  | .abort _ => fun _ => []
  | .live _ _ _ t _ => t

def response {R} (U : Family R) (A : U.Program) (P : BitProtocol) (n : ℕ)
    (b : Bool) (p : Prepared (U.machines.Memory A n) P n) : Response where
  dim := p.quantum.1
  state := p.quantum.2
  action := match p with
    | .fallback G π s r => Response.deterministic
        (if b then [] else GraphWire.encode (.full (honestFullResponse P n G.graph π s r)))
    | .abort _ => Response.deterministic []
    | .live x G j t state =>
        eraseControl ((U.circuits A P n x G state.1).answer j t b state.2.1)
  graph := p.graph
  transcripts := p.transcripts

private theorem fallback_response {R} (U : Family R) (A : U.Program) (P : BitProtocol) (n : ℕ)
    (b : Bool) (G : GraphInstance) (π : Relabeling G.vertices)
    (s : Edge G.vertices → Bits (P.senderCoins n)) (r : Edge G.vertices → Bits (P.receiverCoins n)) :
    (response U A P n b (.fallback G π s r)).law =
      PMF.pure ⟨G, honestCommit P n G.graph π s r,
        if b then [] else GraphWire.encode (.full (honestFullResponse P n G.graph π s r))⟩ :=
  Response.constant_law _ _ _

private theorem fallback_bind {R} (U : Family R) (A : U.Program) (P : BitProtocol) (n : ℕ)
    (b : Bool) (G : GraphInstance) :
    (fallbackBefore P n G).bind (fun x => (response U A P n b x).law) =
      SelectedWire.fallback P n G b := by
  simp only [fallbackBefore, SelectedWire.fallback, PMF.bind_bind, PMF.bind_map,
    Function.comp_def, fallback_response]
  rfl

private theorem live_bind {R} (U : Family R) (A : U.Program) (P : BitProtocol) (n : ℕ)
    (b : Bool) (x : Message) (G : GraphInstance) (j : ℕ) (s : U.machines.Memory A n) :
    (liveBefore P n x G (U.machines.prover A P n x G) j s).bind
      (fun p => (response U A P n b p).law) =
        SelectedWire.forced P n G (U.machines.prover A P n x G) j s b := by
  simp only [liveBefore, SelectedWire.forced, PMF.bind_map, Function.comp_def]
  congr 1
  funext mem
  cases mem with
  | none => exact Response.constant_law _ _ _
  | some mem =>
    obtain ⟨t, st⟩ := mem
    rcases st with ⟨d, c, ρ⟩
    simp only [response, Prepared.quantum, Response.law, ProverInstruments.Family.machines,
      ProverInstruments.Circuits.toProver, Action.run, PMF.map_comp]
    let I := (U.circuits A P n x G d).answer j t b c
    change (I.outcomeLaw ρ).map (fun i : Fin I.outcomes => _) =
      (I.outcomeLaw ρ).map (fun i : Fin I.outcomes => _)
    congr 1
    funext i
    change (⟨G, t, ((I.report i).map fun p => (p.1, ())).elim [] Prod.fst⟩ :
      SelectedWire.Packet) = _
    dsimp only [Function.comp_apply]
    generalize he : ((U.circuits A P n x G d).answer j t b c).report i = report
    cases report <;> rfl

theorem packets_before {K R} (U : Family R) (D : WitnessPreservingReduction K R)
    (A : U.Program) (P : BitProtocol) (n : ℕ) (b : Bool) :
    (before U D A P n).bind (fun x => (response U A P n b x).law) =
      SelectedWire.packets U.machines D A P n b := by
  simp only [before, SelectedWire.packets, PMF.bind_bind, select_bind, fallback_bind, live_bind]
  rfl

private theorem support_pure_finite {α : Type*} (a : α) : (PMF.pure a).support.Finite := by
  rw [PMF.support_pure]
  exact Set.finite_singleton a

private theorem support_map_finite {α β : Type*} (p : PMF α) (f : α → β)
    (hp : p.support.Finite) : (p.map f).support.Finite := by
  rw [PMF.support_map]
  exact hp.image f

private theorem support_bind_finite {α β : Type*} (p : PMF α) (f : α → PMF β)
    (hp : p.support.Finite) (hf : ∀ a, (f a).support.Finite) : (p.bind f).support.Finite := by
  rw [PMF.support_bind]
  exact hp.biUnion fun a _ => hf a

private theorem bitRounds_finite {σ h} (P : BitProtocol) (n : ℕ) (A : Prover σ h)
    (send : ∀ j e earlier t s, (A.send j e earlier t s).support.Finite)
    (j : ℕ) (e : Edge h) (earlier : Commitments h) (r : Bits (P.receiverCoins n))
    (k : ℕ) (t : Transcript) (s : σ) : (A.bitRounds P n j e earlier r k t s).support.Finite := by
  induction k generalizing t s with
  | zero => exact support_pure_finite _
  | succ k ih =>
    rw [Prover.bitRounds]
    apply support_bind_finite _ _ (send _ _ _ _ _)
    intro v
    cases v with
    | none => exact support_pure_finite _
    | some v => exact ih _ _

private theorem commitEdges_finite {σ h} (P : BitProtocol) (n : ℕ) (A : Prover σ h)
    (send : ∀ j e earlier t s, (A.send j e earlier t s).support.Finite)
    (j : ℕ) (edges : List (Edge h)) (t : Commitments h) (s : σ) :
    (A.commitEdges P n j edges t s).support.Finite := by
  induction edges generalizing t s with
  | nil => exact support_pure_finite _
  | cons e rest ih =>
    rw [Prover.commitEdges]
    apply support_bind_finite _ _ (Set.toFinite _)
    intro r
    apply support_bind_finite _ _ (bitRounds_finite P n A send j e t r _ _ _)
    intro v
    cases v with
    | none => exact support_pure_finite _
    | some v => exact ih _ _

private theorem process_finite {σ : Type} (F : Process σ) (initial : F.initial.support.Finite)
    (step : ∀ j s, (F.step j s).support.Finite) (j : ℕ) : (F.run j).support.Finite := by
  induction j with
  | zero => exact support_map_finite _ _ initial
  | succ j ih =>
    rw [Process.run]
    apply support_bind_finite _ _ ih
    intro prior
    cases prior with
    | none => exact support_pure_finite _
    | some s => exact step j s

private theorem select_finite {σ α : Type} (F : Process σ) (failed : PMF α)
    (live : ℕ → σ → PMF α) (run : ∀ j, (F.run j).support.Finite)
    (hf : failed.support.Finite) (hl : ∀ j s, (live j s).support.Finite) (j : ℕ) :
    (SelectedWire.select F failed live j).support.Finite := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    rw [SelectedWire.select]
    apply support_bind_finite _ _ (Set.toFinite _)
    intro b
    cases b
    · exact ih
    · simp only [ite_true]
      apply support_bind_finite _ _ (run j)
      intro prior
      cases prior with
      | none => exact hf
      | some s => exact hl j s

private theorem action_finite {C d} (I : Action C d) (ρ : State d) :
    (I.run ρ).support.Finite :=
  support_map_finite _ _ (Set.toFinite _)

/-- The selected checkpoint has finite support whenever the generator does.
All later randomness comes from finite instrument outcomes and public tapes. -/
theorem before_finite {K R} (U : Family R) (D : WitnessPreservingReduction K R)
    (A : U.Program) (P : BitProtocol) (n : ℕ) (generated : (U.generate A n).support.Finite) :
    (before U D A P n).support.Finite := by
  unfold before
  apply support_bind_finite _ _ generated
  intro sample
  let G := D.target n sample.statement
  let B := U.machines.prover A P n sample.statement G
  have commit (j st) : (B.commit P n j st).support.Finite := by
    apply commitEdges_finite
    intro j e earlier t s
    rcases s with ⟨d, c, ρ⟩
    exact support_map_finite _ _ (action_finite
      ((U.circuits A P n sample.statement G d).send j e earlier t c) ρ)
  have answer (j t b s) : (B.answer j t b s).support.Finite := by
    rcases s with ⟨d, c, ρ⟩
    exact support_map_finite _ _ (action_finite
      ((U.circuits A P n sample.statement G d).answer j t b c) ρ)
  apply select_finite
  · apply process_finite
    · exact support_pure_finite _
    · intro j st
      change (B.round P n (WireSoundness.verifier P n G) j st).support.Finite
      unfold Prover.round
      apply support_bind_finite _ _ (commit j st)
      intro history
      apply support_bind_finite _ _ (Set.toFinite _)
      intro b
      cases history with
      | none => exact support_pure_finite _
      | some q => exact support_map_finite _ _ (answer j q.1 b q.2)
  · unfold fallbackBefore
    apply support_bind_finite _ _ (Set.toFinite _)
    intro s
    apply support_map_finite _ _ (Set.toFinite _)
  · intro j st
    exact support_map_finite _ _ (commit j st)

def beforeIndex {K R} (U : Family R) (D : WitnessPreservingReduction K R)
    (A : U.Program) (P : BitProtocol) (n : ℕ) (generated : (U.generate A n).support.Finite) :
    letI := (before_finite U D A P n generated).to_subtype
    letI := Fintype.ofFinite (before U D A P n).support
    Fin (Fintype.card (before U D A P n).support) ≃ (before U D A P n).support := by
  letI : Finite ↥(before U D A P n).support := (before_finite U D A P n generated).to_subtype
  letI : Fintype ↥(before U D A P n).support := Fintype.ofFinite _
  exact (Fintype.equivFin _).symm

private def diagonalLaw {d : ℕ} (ρ : Operator d) (positive : ρ.PosSemidef)
    (trace : ρ.trace = 1) : PMF (Fin d) :=
  PMF.ofFintype (fun j => ENNReal.ofReal (ρ j j).re) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
      (Complex.nonneg_iff.mp (positive.diag_nonneg (i := j))).1)]
    have h := congrArg Complex.re trace
    simpa only [Matrix.trace, Matrix.diag, Complex.re_sum, Complex.one_re, ENNReal.ofReal_one]
      using congrArg ENNReal.ofReal h)

namespace Response

variable (L : Response)

abbrev outDim : ℕ := L.dim * InstrumentDilation.workspace L.action.instrument

def dilation : Matrix (Fin L.outDim) (Fin L.dim) ℂ :=
  InstrumentDilation.embed L.action.instrument

def outState : Operator L.outDim := L.dilation * L.state.density * L.dilationᴴ

theorem outState_pos : L.outState.PosSemidef :=
  L.state.positive.mul_mul_conjTranspose_same L.dilation

theorem outState_trace : L.outState.trace = 1 := by
  unfold outState dilation
  rw [Matrix.trace_mul_cycle, InstrumentDilation.embed_isometry, Matrix.one_mul, L.state.normalized]

def read (j : Fin L.outDim) : SelectedWire.Packet :=
  match ((InstrumentDilation.coordinate L.action.instrument).symm j).2 with
  | none => ⟨L.graph, L.transcripts, []⟩
  | some r => L.packet r.1

private def operation (r : InstrumentDilation.Record L.action.instrument) : Operator L.dim :=
  match r with
  | none => 0
  | some o => L.action.instrument.kraus o.1 o.2

private theorem outState_entry (i : Fin L.dim) (r : InstrumentDilation.Record L.action.instrument) :
    let j := InstrumentDilation.coordinate L.action.instrument (i, r)
    L.outState j j = (L.operation r * L.state.density * (L.operation r)ᴴ) i i := by
  have h (k) : L.dilation (InstrumentDilation.coordinate L.action.instrument (i, r)) k =
      L.operation r i k := by
    rw [dilation, InstrumentDilation.embed_coordinate]
    cases r <;> rfl
  simp only [outState, Matrix.mul_apply, Matrix.conjTranspose_apply, h]

private theorem read_coordinate (i : Fin L.dim) (r : InstrumentDilation.Record L.action.instrument) :
    L.read (InstrumentDilation.coordinate L.action.instrument (i, r)) =
      match r with
      | none => ⟨L.graph, L.transcripts, []⟩
      | some o => L.packet o.1 := by
  simp only [read, Equiv.symm_apply_apply]

private theorem sum_report_weight (i : Fin L.action.outcomes) :
    (∑ k : Fin (L.action.instrument.rank i), ∑ j : Fin L.dim,
      ENNReal.ofReal ((L.action.instrument.kraus i k * L.state.density *
        (L.action.instrument.kraus i k)ᴴ) j j).re) = L.action.outcomeLaw L.state i := by
  change _ = ENNReal.ofReal (L.action.weight L.state i)
  have hn (k : Fin (L.action.instrument.rank i)) :
      (L.action.instrument.kraus i k * L.state.density *
        (L.action.instrument.kraus i k)ᴴ).PosSemidef :=
    L.state.positive.mul_mul_conjTranspose_same _
  rw [Action.weight, Action.branch, Matrix.trace_sum, Complex.re_sum,
    ENNReal.ofReal_sum_of_nonneg (fun k _ => (Complex.nonneg_iff.mp (hn k).trace_nonneg).1)]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
  rw [
    ENNReal.ofReal_sum_of_nonneg (fun j _ =>
      (Complex.nonneg_iff.mp ((hn k).diag_nonneg (i := j))).1)]

/-- The actual measured coordinates of the Stinespring dilation have the
instrument's packet law, before any wire parsing or acceptance test. -/
theorem born_law : (diagonalLaw L.outState L.outState_pos L.outState_trace).map L.read = L.law := by
  classical
  ext packet
  rw [Response.law, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
  let weight (j : Fin L.outDim) :=
    if packet = L.read j then ENNReal.ofReal (L.outState j j).re else 0
  change (∑ j, weight j) = _
  rw [← (InstrumentDilation.coordinate L.action.instrument).sum_comp weight]
  rw [Fintype.sum_prod_type_right' (fun i r =>
    weight (InstrumentDilation.coordinate L.action.instrument (i, r)))]
  rw [Fintype.sum_option, Fintype.sum_sigma]
  simp only [weight, L.outState_entry, L.read_coordinate, operation, Matrix.zero_mul,
    Matrix.zero_apply, Complex.zero_re, ENNReal.ofReal_zero, ite_self,
    Finset.sum_const_zero, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : packet = L.packet i
  · simp only [hi, ite_true]
    exact L.sum_report_weight i
  · simp only [hi, ite_false, Finset.sum_const_zero]

end Response

/-- The rectangular coordinate embedding for an initialized physical sector. -/
def insert {d e : ℕ} (coord : Fin d ↪ Fin e) : Matrix (Fin e) (Fin d) ℂ :=
  fun i j => if i = coord j then 1 else 0

private theorem insert_isometry {d e : ℕ} (coord : Fin d ↪ Fin e) :
    (insert coord)ᴴ * insert coord = 1 := by
  ext i j : 1
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (coord i) (Finset.mem_univ _)]
  · simp [insert, Matrix.conjTranspose_apply, Matrix.one_apply, coord.injective.eq_iff]
  · intro y _ hy
    simp [insert, Matrix.conjTranspose_apply, hy]

private theorem insert_entry {d e : ℕ} (coord : Fin d ↪ Fin e) (ρ : Operator d)
    (i j : Fin d) : (insert coord * ρ * (insert coord)ᴴ) (coord i) (coord j) = ρ i j := by
  have hleft (k : Fin d) : (insert coord * ρ) (coord i) k = ρ i k := by
    simp [Matrix.mul_apply, insert, coord.injective.eq_iff, ite_mul]
  have hright (k : Fin d) : (insert coord)ᴴ k (coord j) = if j = k then 1 else 0 := by
    simp [insert, Matrix.conjTranspose_apply, coord.injective.eq_iff]
  rw [Matrix.mul_apply]
  simp only [hleft, hright, mul_ite, mul_one, mul_zero]
  simp

private theorem insert_outside {d e : ℕ} (coord : Fin d ↪ Fin e) (ρ : Operator d)
    (j k : Fin e) (outside : ∀ i, j ≠ coord i) : (insert coord * ρ * (insert coord)ᴴ) j k = 0 := by
  have hleft (i : Fin d) : (insert coord * ρ) j i = 0 := by
    simp [Matrix.mul_apply, insert, outside]
  simp [Matrix.mul_apply, hleft, insert]

private theorem embed_outcome_mass {d e : ℕ} (coord : Fin d ↪ Fin e) (ρ : Operator d)
    (positive : ρ.PosSemidef) (trace : ρ.trace = 1) {α : Type*} [DecidableEq α]
    (view : Fin e → α) (a : α) :
    (∑ j, if a = view j then ENNReal.ofReal ((insert coord * ρ * (insert coord)ᴴ) j j).re else 0) =
      ((diagonalLaw ρ positive trace).map (view ∘ coord)) a := by
  let f (j : Fin e) :=
    if a = view j then ENNReal.ofReal ((insert coord * ρ * (insert coord)ᴴ) j j).re else 0
  change (∑ j, f j) = _
  calc
    _ = ∑ j ∈ Finset.univ.map coord, f j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have hout (i : Fin d) : j ≠ coord i := fun h =>
        hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, h.symm⟩)
      simp [f, insert_outside coord ρ j j hout]
    _ = _ := by
      rw [Finset.sum_map, PMF.map_apply, tsum_fintype]
      simp only [f, insert_entry]
      apply Finset.sum_congr rfl
      intro j _
      have hj : diagonalLaw ρ positive trace j = ENNReal.ofReal (ρ j j).re := rfl
      by_cases h : a = view (coord j) <;> simp only [Function.comp_apply, hj, h, ite_true, ite_false]

/-- Restrict a disjoint coordinate layout to one of its sectors. -/
def component {ι : Type*} {f : ι → Type*} {α : Type*}
    (e : (Σ i, f i) ↪ α) (i : ι) : f i ↪ α :=
  ⟨fun j => e ⟨i, j⟩, fun _ _ h => by
    have he := e.injective h
    cases he
    rfl⟩

def responseGate {P n d M} (Q : ResponseMeasurement.Round P n d M) (full : Operator d)
    (b : Bool) : Operator d :=
  if b then Q.rotation.val * full else full

def prefixWeight {α : Type*} {k : ℕ} (μ : PMF α) (index : Fin k ≃ μ.support) (i : Fin k) : ℝ :=
  (μ (index i).val).toReal

theorem prefixWeight_sum {α : Type*} {k : ℕ} (μ : PMF α) (index : Fin k ≃ μ.support) :
    ∑ i, prefixWeight μ index i = 1 := by
  have hs : Function.support (μ : α → ℝ≥0∞) ⊆ μ.support :=
    fun x hx => (PMF.mem_support_iff μ x).mpr hx
  have ht : (∑' i : Fin k, μ (index i).val) = 1 := by
    rw [index.tsum_eq (fun x => μ x.val), tsum_subtype_eq_of_support_subset hs, μ.tsum_coe]
  have hm : (∑ i, μ (index i).val) = 1 := by
    simpa only [tsum_fintype] using ht
  have h := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_sum (fun i _ => μ.apply_ne_top (index i).val), ENNReal.toReal_one] at h
  exact h

/-- The prechallenge state is the block-diagonal mixture of the live
posterior memories and deterministic fallback or abort sectors. -/
def preparedDensity {σ P n d k} (μ : PMF (Prepared ((s : ℕ) × (σ × State s)) P n))
    (index : Fin k ≃ μ.support) (input : (Σ i : Fin k, Fin (index i).val.quantum.1) ↪ Fin d) :
    Operator d :=
  ∑ i, (prefixWeight μ index i : ℂ) •
    (insert (component input i) * (index i).val.quantum.2.density * (insert (component input i))ᴴ)

theorem preparedDensity_normalized {σ P n d k}
    (μ : PMF (Prepared ((s : ℕ) × (σ × State s)) P n))
    (index : Fin k ≃ μ.support) (input : (Σ i : Fin k, Fin (index i).val.quantum.1) ↪ Fin d) :
    (preparedDensity μ index input).trace = 1 := by
  unfold preparedDensity
  rw [Matrix.trace_sum]
  have h (i : Fin k) :
      ((prefixWeight μ index i : ℂ) • (insert (component input i) *
        (index i).val.quantum.2.density * (insert (component input i))ᴴ)).trace =
        (prefixWeight μ index i : ℂ) := by
    rw [Matrix.trace_smul, Matrix.trace_mul_cycle, insert_isometry, Matrix.one_mul,
      State.normalized, smul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl (fun i _ => h i), ← Complex.ofReal_sum, prefixWeight_sum,
    Complex.ofReal_one]

theorem preparedDensity_positive {σ P n d k}
    (μ : PMF (Prepared ((s : ℕ) × (σ × State s)) P n))
    (index : Fin k ≃ μ.support) (input : (Σ i : Fin k, Fin (index i).val.quantum.1) ↪ Fin d) :
    (preparedDensity μ index input).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro i _
  have h : (0 : ℂ) ≤ (prefixWeight μ index i : ℂ) := by
    exact Complex.nonneg_iff.mpr ⟨ENNReal.toReal_nonneg,
      Complex.ofReal_im (prefixWeight μ index i)⟩
  exact ((index i).val.quantum.2.positive.mul_mul_conjTranspose_same
    (insert (component input i))).smul h

/-- Reading an initialized sector recovers its original unnormalized memory. -/
theorem preparedDensity_sector {σ P n d k}
    (μ : PMF (Prepared ((s : ℕ) × (σ × State s)) P n))
    (index : Fin k ≃ μ.support) (input : (Σ i : Fin k, Fin (index i).val.quantum.1) ↪ Fin d)
    (i : Fin k) :
    (preparedDensity μ index input).submatrix (component input i) (component input i) =
      (prefixWeight μ index i : ℂ) • (index i).val.quantum.2.density := by
  ext a b : 1
  simp only [preparedDensity, Matrix.submatrix_apply, Matrix.sum_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp only [Matrix.smul_apply, insert_entry]
  · intro j _ hj
    have hne (r : Fin (index j).val.quantum.1) : component input i a ≠ component input j r := by
      intro he
      exact hj ((congrArg Sigma.fst (input.injective he)).symm)
    simp only [Matrix.smul_apply, insert_outside _ _ _ _ hne, smul_zero]

/-- Physical layouts for the finite selected-prefix support. A checkpoint
densely embeds the original prechallenge mixture, then the response gate
acts on each initialized input block by that history's actual instrument.
The output labels are raw packets, including abort and malformed words. -/
structure Sectors {K R} (U : Family R) (D : WitnessPreservingReduction K R)
    (A : U.Program) (P : BitProtocol) (n : ℕ) {d M : ℕ}
    (Q : ResponseMeasurement.Round P n d M) where
  size : ℕ
  index : Fin size ≃ (before U D A P n).support
  input : (Σ i : Fin size, Fin (index i).val.quantum.1) ↪ Fin d
  output : ∀ b, (Σ i : Fin size, Fin (response U A P n b (index i).val).outDim) ↪ Fin d
  checkpoint : Operator d
  prepared : checkpoint = preparedDensity (before U D A P n) index input
  full : unitaryGroup (Fin d) ℂ
  fullState : Q.density = full.val * checkpoint * full.valᴴ
  operation : ∀ b i, responseGate Q full.val b * insert (component input i) =
    insert (component (output b) i) * (response U A P n b (index i).val).dilation
  wire : ∀ b i j, SelectedWire.packet (Q.layout b) (output b ⟨i, j⟩) =
    (response U A P n b (index i).val).read j

namespace Sectors

variable {K R U D A P n d M Q} (S : Sectors (K := K) (R := R) (d := d) (M := M) U D A P n Q)

private abbrev responseAt (b : Bool) (i : Fin S.size) : Response :=
  response U A P n b (S.index i).val

private def block (b : Bool) (i : Fin S.size) : Operator d :=
  let out := insert (component (S.output b) i)
  out * (S.responseAt b i).outState * outᴴ

private theorem block_pos (b : Bool) (i : Fin S.size) : (S.block b i).PosSemidef :=
  (S.responseAt b i).outState_pos.mul_mul_conjTranspose_same _

private theorem output_blocks (b : Bool) :
    Q.outputState b = ∑ i, (prefixWeight (before U D A P n) S.index i : ℂ) • S.block b i := by
  let gate : Operator d := responseGate Q S.full.val b
  have hb : Q.outputState b = gate * S.checkpoint * gateᴴ := by
    cases b
    · exact S.fullState
    · change Q.rotation.val * Q.density * Q.rotation.valᴴ =
        (Q.rotation.val * S.full.val) * S.checkpoint * (Q.rotation.val * S.full.val)ᴴ
      rw [S.fullState, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
  rw [hb, S.prepared]
  unfold preparedDensity
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  let src := insert (component S.input i)
  let out := insert (component (S.output b) i)
  let ρ := (S.index i).val.quantum.2.density
  let J : Matrix (Fin (S.responseAt b i).outDim) (Fin (S.index i).val.quantum.1) ℂ :=
    (S.responseAt b i).dilation
  have h : gate * src = out * J := S.operation b i
  change gate * (src * ρ * srcᴴ) * gateᴴ = out * (J * ρ * Jᴴ) * outᴴ
  calc
    _ = (gate * src) * ρ * (gate * src)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [h]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem packet_in_block [DecidableEq SelectedWire.Packet] (b : Bool) (i : Fin S.size)
    (packet : SelectedWire.Packet) :
    (∑ j, if packet = SelectedWire.packet (Q.layout b) j
      then ENNReal.ofReal (S.block b i j j).re else 0) = (S.responseAt b i).law packet := by
  rw [block, embed_outcome_mass _ _ (S.responseAt b i).outState_pos (S.responseAt b i).outState_trace]
  have hp : (SelectedWire.packet (Q.layout b) ∘ component (S.output b) i) =
      (S.responseAt b i).read :=
    funext (fun j => S.wire b i j)
  rw [hp, Response.born_law]

theorem bind_support {α β : Type*} {k : ℕ} (μ : PMF α) (index : Fin k ≃ μ.support)
    (f : α → PMF β) (a : β) :
    (μ.bind f) a = ∑ i, μ (index i).val * f (index i).val a := by
  rw [PMF.bind_apply]
  let g (x : α) := μ x * f x a
  have hs : Function.support g ⊆ μ.support := by
    intro x h
    apply (PMF.mem_support_iff _ _).mpr
    intro hz
    exact h (by simp [g, hz])
  rw [← tsum_subtype_eq_of_support_subset hs, ← index.tsum_eq (fun x => g x.val), tsum_fintype]

include S in
/-- Packet equality is derived from the original selected prefix weights,
the physical local gate columns, and the visible coordinate labels. -/
theorem packets (b : Bool) :
    (Q.outcome b).map (SelectedWire.packet (Q.layout b)) = SelectedWire.packets U.machines D A P n b := by
  classical
  rw [← packets_before U D A P n b]
  ext packet
  rw [PMF.map_apply, tsum_fintype, bind_support (before U D A P n) S.index]
  let f (j : Fin d) := SelectedWire.packet (Q.layout b) j
  let μ := before U D A P n
  change (∑ j, if packet = f j then ENNReal.ofReal (Q.outputState b j j).re else 0) =
    ∑ i, μ (S.index i).val * (S.responseAt b i).law packet
  calc
    _ = ∑ j, ∑ i, μ (S.index i).val *
      (if packet = f j then ENNReal.ofReal (S.block b i j j).re else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : packet = f j
      · simp only [h, ite_true]
        rw [S.output_blocks, Matrix.sum_apply, Complex.re_sum,
          ENNReal.ofReal_sum_of_nonneg (fun i _ => ?_)]
        · apply Finset.sum_congr rfl
          intro i _
          simp only [Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, prefixWeight]
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (μ.apply_ne_top _)]
        · simp only [Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          exact mul_nonneg ENNReal.toReal_nonneg
            (Complex.nonneg_iff.mp ((S.block_pos b i).diag_nonneg (i := j))).1
      · simp only [h, ite_false, mul_zero, Finset.sum_const_zero]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum, S.packet_in_block]

end Sectors

end
end OwfCommit.ProverResponseLaw
