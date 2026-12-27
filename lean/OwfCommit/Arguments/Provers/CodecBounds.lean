import OwfCommit.Arguments.Provers.RowCodec
import OwfCommit.Arguments.Provers.UniformCosts

/-! Classical row widths from the generator and the actual graph
commitment. The native message lengths remain the primitive bounds. -/
namespace OwfCommit.NPCodecBounds

open ArgumentReduction GraphInteraction HamiltonianProtocol PrefixExecution SequentialSoundness
open RelationExecution ProverInstruments ProverResponseLaw NPReachableRows
open scoped Classical

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1600

open private OwfCommit.NPStreamSource.prefix_packed OwfCommit.NPStreamSource.packMemory
  OwfCommit.NPStreamSource.fixedProcess OwfCommit.NPStreamSource.initialState
  from OwfCommit.Arguments.Provers.StreamSource
open private OwfCommit.NPSelectedWire.packMemory OwfCommit.NPSelectedWire.packReport from OwfCommit.Arguments.Provers.SelectedWire
open private OwfCommit.NPRowCodec.binary_width_le from OwfCommit.Arguments.Provers.RowCodec
open private OwfCommit.NPGenerator.vertexBound from OwfCommit.Arguments.Provers.Generator
open private OwfCommit.NPUniformCosts.poly_const OwfCommit.NPUniformCosts.poly_le
  OwfCommit.NPUniformCosts.poly_add OwfCommit.NPUniformCosts.poly_mul
  OwfCommit.NPUniformCosts.poly_pow from OwfCommit.Arguments.Provers.UniformCosts
open HonestArgumentCost (Polynomial)

local notation "poly_const" => OwfCommit.NPUniformCosts.poly_const
local notation "poly_le" => OwfCommit.NPUniformCosts.poly_le
local notation "poly_add" => OwfCommit.NPUniformCosts.poly_add
local notation "poly_mul" => OwfCommit.NPUniformCosts.poly_mul
local notation "poly_pow" => OwfCommit.NPUniformCosts.poly_pow

set_option allowUnsafeReducibility true in
attribute [local reducible] ProverInstruments.Family.machines NPGenerator.install

private theorem selected_live {σ X : Type} (F : Process σ) (fallback : PMF X) (live : ℕ → σ → PMF X)
    (q : X) (excluded : q ∉ fallback.support) (k : ℕ)
    (hit : q ∈ (SelectedWire.select F fallback live k).support) :
    ∃ j < k, ∃ s, some s ∈ (F.run j).support ∧ q ∈ (live j s).support := by
  induction k with
  | zero => exact (excluded hit).elim
  | succ k ih =>
    rw [SelectedWire.select,PMF.mem_support_bind_iff] at hit
    obtain ⟨choice,_,hit⟩ := hit
    cases choice with
    | false =>
      obtain ⟨j,bound,s,reached,hit⟩ := ih hit
      exact ⟨j,Nat.lt_trans bound (Nat.lt_succ_self _),s,reached,hit⟩
    | true =>
      rw [ite_eq_left rfl,PMF.mem_support_bind_iff] at hit
      obtain ⟨prior,reached,hit⟩ := hit
      cases prior with
      | none => exact (excluded hit).elim
      | some s => exact ⟨k,Nat.lt_succ_self _,s,reached,hit⟩

private theorem fallback_excludes {C : Type} (P : BitProtocol) (n : ℕ) (G : GraphInstance)
    (q : Prepared ((d : ℕ) × (C × State d)) P n) (row : Row C)
    (live : toRow q = some row) : q ∉ (fallbackBefore P n G).support := by
  intro hit
  rw [fallbackBefore,PMF.mem_support_bind_iff] at hit
  obtain ⟨sender,_,hit⟩ := hit
  rw [PMF.mem_support_map_iff] at hit
  obtain ⟨receiver,_,rfl⟩ := hit
  cases live

variable {K : ReductionModel} {R : Relation} (U : Family R) (D : WitnessPreservingReduction K R)
  (A : U.Program) (P : BitProtocol) (n : ℕ)
  (gens : U.Program → ℕ → NPGenerator.Generator R)

local notation "I" => NPGenerator.install U gens
local notation "Rows" => Row (U.Control A n)
local notation "Prepared₀" => Prepared ((I).machines.Memory A n) P n

private theorem original_commit_prefix (row : Rows) (registered : row ∈ table U D A P n gens) :
    ∃ sample ∈ (gens A n).law.support, ∃ j < logSquaredRounds n,
      let G := D.target n sample.statement
      ∃ (t : Commitments G.vertices) (start stop : U.Control A n × State sample.prover.dim),
        some start ∈ ((OwfCommit.NPStreamSource.fixedProcess I D A P n sample.statement sample.prover).run j).support ∧
        some (t,stop) ∈ ((U.circuits A P n sample.statement G sample.prover.dim).toProver.commit P n j start).support ∧
        row = ⟨sample.statement,G,j,t,stop.1,sample.prover.dim⟩ := by
  obtain ⟨q,support,shape⟩ := (table_iff U D A P n gens row).mp registered
  rw [before,PMF.mem_support_bind_iff] at support
  obtain ⟨sample,generated,selected⟩ := support
  let G := D.target n sample.statement
  let F := (I).machines.sampleRun D WireSoundness.verifier A P n sample
  let live := fun j st => liveBefore P n sample.statement G ((I).machines.prover A P n sample.statement G) j st
  obtain ⟨j,bound,st,reached,committed⟩ := selected_live F (fallbackBefore P n G) live q
    (fallback_excludes P n G q row shape) (logSquaredRounds n) selected
  change some st ∈
    (((I).machines.sampleRun D WireSoundness.verifier A P n sample).run j).support at reached
  rw [OwfCommit.NPStreamSource.prefix_packed I D A P n sample j,PMF.mem_support_map_iff] at reached
  obtain ⟨earlier,priorReached,eq⟩ := reached
  rcases earlier with _ | prior
  · cases eq
  · have value : OwfCommit.NPStreamSource.packMemory I A n prior = st := Option.some.inj eq
    subst st
    change q ∈ (liveBefore P n sample.statement G ((I).machines.prover A P n sample.statement G) j
      (OwfCommit.NPSelectedWire.packMemory I A n prior)).support at committed
    rw [liveBefore,NPSelectedWire.commit_packed I A P n sample.statement G j prior,
      PMF.map_comp,PMF.mem_support_map_iff] at committed
    obtain ⟨out,committed,eq⟩ := committed
    rcases out with _ | ⟨t,stop⟩
    · subst q
      cases shape
    · subst q
      exact ⟨sample,generated,j,bound,t,prior,stop,priorReached,committed,(Option.some.inj shape).symm⟩

/-- A registered row is produced by the original live commitment on a
generated instance, at an original repetition, with the generator's
private dimension. The final posterior is still the actual posterior. -/
theorem original_commit (row : Rows) (registered : row ∈ table U D A P n gens) :
    ∃ sample ∈ (gens A n).law.support, ∃ j < logSquaredRounds n,
      let G := D.target n sample.statement
      ∃ (t : Commitments G.vertices) (start stop : U.Control A n × State sample.prover.dim),
        some (t,stop) ∈ ((U.circuits A P n sample.statement G sample.prover.dim).toProver.commit P n j start).support ∧
        row = ⟨sample.statement,G,j,t,stop.1,sample.prover.dim⟩ := by
  obtain ⟨sample,generated,j,bound,t,start,stop,_,commitment,eq⟩ :=
    original_commit_prefix U D A P n gens row registered
  exact ⟨sample,generated,j,bound,t,start,stop,commitment,eq⟩

private theorem exchange_count {σ : Type} {h : ℕ} (B : Prover σ h) (j : ℕ) (e : Edge h)
    (earlier : Commitments h) (r : Bits (P.receiverCoins n)) (k : ℕ)
    (t u : Transcript) (start stop : σ)
    (hit : some (u,stop) ∈ (B.bitRounds P n j e earlier r k t start).support) :
    u.length = t.length+k := by
  induction k generalizing t start with
  | zero =>
    rw [Prover.bitRounds,PMF.mem_support_pure_iff] at hit
    cases hit
    simp
  | succ k ih =>
    rw [Prover.bitRounds,PMF.mem_support_bind_iff] at hit
    obtain ⟨out,_,reached⟩ := hit
    rcases out with _ | ⟨w,next⟩
    · simp only [PMF.mem_support_pure_iff,reduceCtorEq] at reached
    · have eq := ih (t ++ [(w,P.reply n r t w)]) next reached
      simp only [List.length_append,List.length_singleton] at eq
      omega

private theorem commit_invariant {σ : Type} {h : ℕ} (B : Prover σ h) (j : ℕ) (good : Transcript → Prop)
    (fresh : ∀ e earlier r start t stop,
      some (t,stop) ∈ (B.bitRounds P n j e earlier r (P.rounds n) [] start).support → good t)
    (es : List (Edge h)) (t u : Commitments h) (start stop : σ)
    (early : ∀ e, e ∉ es → good (t e))
    (hit : some (u,stop) ∈ (B.commitEdges P n j es t start).support) :
    ∀ e, good (u e) := by
  induction es generalizing t start with
  | nil =>
    rw [Prover.commitEdges,PMF.mem_support_pure_iff] at hit
    cases hit
    exact fun _ => early _ (by simp)
  | cons e es ih =>
    rw [Prover.commitEdges,PMF.mem_support_bind_iff] at hit
    obtain ⟨r,_,hit⟩ := hit
    rw [PMF.mem_support_bind_iff] at hit
    obtain ⟨out,reached,hit⟩ := hit
    rcases out with _ | ⟨t',next⟩
    · simp only [PMF.mem_support_pure_iff,reduceCtorEq] at hit
    · apply ih _ next _ hit
      intro f outside
      by_cases same : f = e
      · subst f
        simpa only [Function.update_self] using fresh e t r start t' next reached
      · rw [Function.update_of_ne same]
        exact early f (by simp [same,outside])

private theorem complete_commit_invariant {σ : Type} {h : ℕ} (B : Prover σ h) (j : ℕ) (good : Transcript → Prop)
    (fresh : ∀ e earlier r start t stop,
      some (t,stop) ∈ (B.bitRounds P n j e earlier r (P.rounds n) [] start).support → good t)
    (t : Commitments h) (start stop : σ)
    (hit : some (t,stop) ∈ (B.commit P n j start).support) :
    ∀ e, good (t e) :=
  commit_invariant P n B j good fresh _ _ t start stop
    (fun e miss => (miss (mem_edgeOrder e)).elim) hit

theorem exchanges_eq (row : Rows) (registered : row ∈ table U D A P n gens) :
    ∀ e, (row.commitments e).length = P.rounds n := by
  obtain ⟨sample,_,j,_,t,start,stop,committed,rfl⟩ := original_commit U D A P n gens row registered
  refine complete_commit_invariant P n _ j (fun t => t.length = P.rounds n) ?_ t start stop committed
  intro e before r a b c hit
  simpa only [List.length_nil,zero_add] using exchange_count P n _ j e before r _ [] b a c hit

def Fits (w : ℕ) (t : Transcript) : Prop :=
  ∀ pair ∈ t, pair.1.length ≤ w ∧ pair.2.length ≤ w

/-- Bounds on actual primitive reports. Only the generated statement,
at its native dimension, is needed on the sender side. -/
structure WireBounds (w : ℕ) where
  send : ∀ sample ∈ (gens A n).law.support,
    let G := D.target n sample.statement
    let V := U.circuits A P n sample.statement G sample.prover.dim
    ∀ j e earlier t c (o : Fin (V.send j e earlier t c).outcomes) msg c',
      (V.send j e earlier t c).report o = some (msg,c') → msg.length ≤ w
  reply : ∀ r t m, Fits w t → m.length ≤ w → (P.reply n r t m).length ≤ w

private theorem exchange_words {σ : Type} {h : ℕ} (B : Prover σ h) (j : ℕ) (e : Edge h)
    (earlier : Commitments h) (r : Bits (P.receiverCoins n)) (w : ℕ)
    (send : ∀ t s msg next, some (msg,next) ∈ (B.send j e earlier t s).support → msg.length ≤ w)
    (reply : ∀ t m, Fits w t → m.length ≤ w → (P.reply n r t m).length ≤ w)
    (k : ℕ) (t u : Transcript) (start stop : σ) (input : Fits w t)
    (hit : some (u,stop) ∈ (B.bitRounds P n j e earlier r k t start).support) : Fits w u := by
  induction k generalizing t start with
  | zero =>
    rw [Prover.bitRounds,PMF.mem_support_pure_iff] at hit
    cases hit
    exact input
  | succ k ih =>
    rw [Prover.bitRounds,PMF.mem_support_bind_iff] at hit
    obtain ⟨out,first,hit⟩ := hit
    rcases out with _ | ⟨msg,next⟩
    · simp only [PMF.mem_support_pure_iff,reduceCtorEq] at hit
    · have words := send t start msg next first
      have carried : Fits w (t ++ [(msg,P.reply n r t msg)]) := by
        intro pair seen
        rcases List.mem_append.mp seen with old | last
        · exact input pair old
        · simp only [List.mem_singleton] at last
          subst pair
          exact ⟨words,reply t msg input words⟩
      exact ih _ next carried hit

private theorem action_report {C : Type} {d : ℕ} (act : Action C d) (ρ : State d)
    (msg : Message) (next : C × State d) (hit : some (msg,next) ∈ (act.run ρ).support) :
    ∃ i, act.report i = some (msg,next.1) := by
  rw [Action.run,PMF.mem_support_map_iff] at hit
  obtain ⟨i,_,reported⟩ := hit
  cases h : act.report i with
  | none => simp only [h,Option.map_none,reduceCtorEq] at reported
  | some result =>
    obtain ⟨word,c⟩ := result
    simp only [h,Option.map_some,Option.some.injEq,Prod.mk.injEq] at reported
    exact ⟨i,h.trans (congrArg some (Prod.ext reported.1 (congrArg Prod.fst reported.2)))⟩

theorem wires_fit (w : ℕ) (B : WireBounds U D A P n gens w) (row : Rows)
    (registered : row ∈ table U D A P n gens) : ∀ e, Fits w (row.commitments e) := by
  obtain ⟨sample,generated,j,_,t,start,stop,committed,rfl⟩ := original_commit U D A P n gens row registered
  let G := D.target n sample.statement
  let V := U.circuits A P n sample.statement G sample.prover.dim
  refine complete_commit_invariant P n V.toProver j (Fits w) ?_ t start stop committed
  intro e earlier r first out final reached
  apply exchange_words P n V.toProver j e earlier r w _ (B.reply r) _ [] out first final _ reached
  · intro tr z msg next support
    obtain ⟨o,reported⟩ := action_report (V.send j e earlier tr z.1) z.2 msg next support
    exact B.send sample generated j e earlier tr z.1 o msg next.1 reported
  · simp [Fits]

private theorem exchange_preserves {σ : Type} {h : ℕ} (B : Prover σ h) (good : σ → Prop)
    (send : ∀ j e earlier t s m next, good s → some (m,next) ∈ (B.send j e earlier t s).support → good next)
    (j : ℕ) (e : Edge h) (earlier : Commitments h) (r : Bits (P.receiverCoins n))
    (k : ℕ) (t u : Transcript) (start stop : σ) (input : good start)
    (hit : some (u,stop) ∈ (B.bitRounds P n j e earlier r k t start).support) : good stop := by
  induction k generalizing t start with
  | zero =>
    rw [Prover.bitRounds,PMF.mem_support_pure_iff] at hit
    cases hit
    exact input
  | succ k ih =>
    rw [Prover.bitRounds,PMF.mem_support_bind_iff] at hit
    obtain ⟨out,reported,hit⟩ := hit
    rcases out with _ | ⟨msg,next⟩
    · simp only [PMF.mem_support_pure_iff,reduceCtorEq] at hit
    · exact ih _ _ (send j e earlier t start msg next input reported) hit

private theorem commit_preserves {σ : Type} {h : ℕ} (B : Prover σ h) (good : σ → Prop)
    (send : ∀ j e earlier t s m next, good s → some (m,next) ∈ (B.send j e earlier t s).support → good next)
    (j : ℕ) (es : List (Edge h)) (t u : Commitments h) (start stop : σ) (input : good start)
    (hit : some (u,stop) ∈ (B.commitEdges P n j es t start).support) : good stop := by
  induction es generalizing t start with
  | nil =>
    rw [Prover.commitEdges,PMF.mem_support_pure_iff] at hit
    cases hit
    exact input
  | cons e es ih =>
    rw [Prover.commitEdges,PMF.mem_support_bind_iff] at hit
    obtain ⟨r,_,hit⟩ := hit
    rw [PMF.mem_support_bind_iff] at hit
    obtain ⟨out,committed,hit⟩ := hit
    rcases out with _ | ⟨tr,next⟩
    · simp only [PMF.mem_support_pure_iff,reduceCtorEq] at hit
    · exact ih _ _ (exchange_preserves P n B good send j e t r _ [] tr start next input committed) hit

private theorem prefix_preserves {σ : Type} {h : ℕ} (B : Prover σ h) (good : σ → Prop)
    (send : ∀ j e earlier t s m next, good s → some (m,next) ∈ (B.send j e earlier t s).support → good next)
    (answer : ∀ j t b s m next, good s → some (m,next) ∈ (B.answer j t b s).support → good next)
    (check : Commitments h → Bool → Message → Bool) (start : σ) (input : good start)
    (k : ℕ) (stop : σ) (hit : some stop ∈ ((B.process P n check (PMF.pure start)).run k).support) :
    good stop := by
  induction k generalizing stop with
  | zero =>
    simp only [Process.run,Prover.process,PMF.pure_map,PMF.mem_support_pure_iff,Option.some.injEq] at hit
    cases hit
    exact input
  | succ k ih =>
    rw [Process.run,PMF.mem_support_bind_iff] at hit
    obtain ⟨prior,reached,hit⟩ := hit
    rcases prior with _ | prior
    · simp only [Process.advance,PMF.mem_support_pure_iff,reduceCtorEq] at hit
    · change some stop ∈ (B.round P n check k prior).support at hit
      rw [Prover.round,PMF.mem_support_bind_iff] at hit
      obtain ⟨committed,commitment,hit⟩ := hit
      rw [PMF.mem_support_bind_iff] at hit
      obtain ⟨b,_,hit⟩ := hit
      rcases committed with _ | ⟨t,last⟩
      · simp only [Prover.openRound,PMF.mem_support_pure_iff,reduceCtorEq] at hit
      · rw [Prover.openRound,PMF.mem_support_map_iff] at hit
        obtain ⟨reported,result,outcome⟩ := hit
        rcases reported with _ | ⟨msg,next⟩
        · cases outcome
        · by_cases accepted : check t b msg = true
          · simp only [accepted,ite_true,Option.some.injEq] at outcome
            subst next
            exact answer k t b last msg stop
              (commit_preserves P n B good send k _ _ t prior last (ih prior reached) commitment) result
          · simp [accepted] at outcome

/-- Width preservation for the classical fields of the actual native
instruments. These premises concern primitive reports, including earlier
answers, and the initial control on generated instances. -/
structure ControlBounds (ctrl : NPRowCodec.ControlCodec (U.Control A n)) (w : ℕ) where
  start : ∀ sample ∈ (gens A n).law.support,
    (ctrl.encode (U.start A n sample.statement (D.target n sample.statement))).length ≤ w
  send : ∀ sample ∈ (gens A n).law.support,
    let G := D.target n sample.statement
    let V := U.circuits A P n sample.statement G sample.prover.dim
    ∀ j e earlier t c (o : Fin (V.send j e earlier t c).outcomes) msg c',
      (ctrl.encode c).length ≤ w → (V.send j e earlier t c).report o = some (msg,c') →
      (ctrl.encode c').length ≤ w
  answer : ∀ sample ∈ (gens A n).law.support,
    let G := D.target n sample.statement
    let V := U.circuits A P n sample.statement G sample.prover.dim
    ∀ j t b c (o : Fin (V.answer j t b c).outcomes) msg c',
      (ctrl.encode c).length ≤ w → (V.answer j t b c).report o = some (msg,c') →
      (ctrl.encode c').length ≤ w

theorem controls_fit (ctrl : NPRowCodec.ControlCodec (U.Control A n)) (w : ℕ)
    (B : ControlBounds U D A P n gens ctrl w) (row : Rows)
    (registered : row ∈ table U D A P n gens) : (ctrl.encode row.control).length ≤ w := by
  obtain ⟨sample,generated,j,_,t,start,stop,priorReached,committed,rfl⟩ :=
    original_commit_prefix U D A P n gens row registered
  let G := D.target n sample.statement
  let V := U.circuits A P n sample.statement G sample.prover.dim
  let good := fun s : U.Control A n × State sample.prover.dim => (ctrl.encode s.1).length ≤ w
  have send : ∀ k e earlier tr s msg next, good s →
      some (msg,next) ∈ (V.toProver.send k e earlier tr s).support → good next := by
    intro k e earlier tr s msg next narrow hit
    obtain ⟨o,reported⟩ := action_report (V.send k e earlier tr s.1) s.2 msg next hit
    exact B.send sample generated k e earlier tr s.1 o msg next.1 narrow reported
  have answer : ∀ k tr b s msg next, good s →
      some (msg,next) ∈ (V.toProver.answer k tr b s).support → good next := by
    intro k tr b s msg next narrow hit
    obtain ⟨o,reported⟩ := action_report (V.answer k tr b s.1) s.2 msg next hit
    exact B.answer sample generated k tr b s.1 o msg next.1 narrow reported
  have input : good (U.start A n sample.statement G,OwfCommit.NPStreamSource.initialState sample.prover) :=
    B.start sample generated
  have prior := prefix_preserves P n V.toProver good send answer (WireSoundness.verifier P n G)
    _ input j start priorReached
  exact commit_preserves P n V.toProver good send j _ _ t start stop prior committed

variable (width : ∀ A, ∃ c k : ℕ, ∀ n, (gens A n).width ≤ c*(n+1)^k)

/-- Bounds on the public fields of every registered row come from the
actual generated instance and selected repeated experiment. -/
theorem public_fields (row : Rows) (registered : row ∈ table U D A P n gens) :
    row.statement.length ≤ (gens A n).width ∧
    row.graph.vertices ≤ NPGenerator.vertices U gens D width A n ∧
    row.repetition < logSquaredRounds n ∧
    ∀ e, (row.commitments e).length = P.rounds n := by
  have entries := exchanges_eq U D A P n gens row registered
  obtain ⟨sample,generated,j,bound,t,start,stop,committed,rfl⟩ := original_commit U D A P n gens row registered
  exact ⟨(gens A n).length_le generated,
    NPUniformCosts.generator_graph_bound U D A n gens width sample generated,bound,entries⟩

/-- A live streamed row selected a real edge in the original table. -/
theorem live_slot_lt (valid : PublicStop.Rule) (rounds : 0 < P.rounds n) (slot : ℕ)
    (x : Message) (G : GraphInstance) (j : ℕ) (t : Commitments G.vertices) {d : ℕ}
    (c : U.Control A n) (ρ : State d)
    (supported : some (.live x G j t ⟨d,c,ρ⟩) ∈
      (NPStreamWire.selected U D A P n valid gens slot).support) :
    slot < (edgeOrder G.vertices).length := by
  obtain ⟨e,found⟩ := edge_live U D A P n gens valid rounds slot x G j t c ρ supported
  exact (List.getElem?_eq_some_iff.mp found).choose

/-- A bound on quantum register address bits permits dimension exponential
in that width. The other scalar fields keep their binary headers. -/
def addressWidth (statement vertices repetitions dimBits rounds wire control : ℕ) : ℕ :=
  2*statement+1 + (2*Nat.clog 2 (vertices+1)+1) +
    (2*Nat.clog 2 (repetitions+1)+1) + (2*dimBits+1) +
    vertices^2 * (1 + (2*Nat.clog 2 (rounds+1)+1 + rounds*(4*wire+2))) +
    (2*control+1)

/-- Bound only controls that the original commitment actually reaches. -/
theorem address_fits_on_support (ctrl : NPRowCodec.ControlCodec (U.Control A n))
    (dimBits wire control : ℕ) (B : WireBounds U D A P n gens wire)
    (dimensions : ∀ sample ∈ (gens A n).law.support, Nat.clog 2 (sample.prover.dim+1) ≤ dimBits)
    (controls : ∀ r ∈ table U D A P n gens, (ctrl.encode r.control).length ≤ control)
    (row : Rows) (registered : row ∈ table U D A P n gens) :
    (NPRowCodec.address ctrl row).length ≤
      addressWidth (gens A n).width (NPGenerator.vertices U gens D width A n)
        (logSquaredRounds n) dimBits (P.rounds n) wire control := by
  obtain ⟨statement,vertices,repetition,exchanges⟩ := public_fields U D A P n gens width row registered
  have dimension : Nat.clog 2 (row.dim+1) ≤ dimBits := by
    obtain ⟨sample,generated,j,_,t,start,stop,committed,rfl⟩ := original_commit U D A P n gens row registered
    exact dimensions sample generated
  have payload := wires_fit U D A P n gens wire B row registered
  refine (NPRowCodec.encode_bound ctrl row (P.rounds n) wire (fun e => (exchanges e).le) payload).trans ?_
  have verticesBits := OwfCommit.NPRowCodec.binary_width_le vertices
  have repetitionBits := OwfCommit.NPRowCodec.binary_width_le repetition.le
  have controlBits := controls row registered
  unfold addressWidth
  gcongr

theorem address_fits (ctrl : NPRowCodec.ControlCodec (U.Control A n))
    (dimBits wire control : ℕ) (B : WireBounds U D A P n gens wire)
    (dimensions : ∀ sample ∈ (gens A n).law.support, Nat.clog 2 (sample.prover.dim+1) ≤ dimBits)
    (controls : ∀ c, (ctrl.encode c).length ≤ control)
    (row : Rows) (registered : row ∈ table U D A P n gens) :
    (NPRowCodec.address ctrl row).length ≤
      addressWidth (gens A n).width (NPGenerator.vertices U gens D width A n)
        (logSquaredRounds n) dimBits (P.rounds n) wire control :=
  address_fits_on_support U D A P n gens width ctrl dimBits wire control B dimensions
    (fun row _ => controls row.control) row registered

theorem address_fits_from_primitives (ctrl : NPRowCodec.ControlCodec (U.Control A n))
    (dimBits wire control : ℕ) (B : WireBounds U D A P n gens wire)
    (C : ControlBounds U D A P n gens ctrl control)
    (dimensions : ∀ sample ∈ (gens A n).law.support, Nat.clog 2 (sample.prover.dim+1) ≤ dimBits)
    (row : Rows) (registered : row ∈ table U D A P n gens) :
    (NPRowCodec.address ctrl row).length ≤
      addressWidth (gens A n).width (NPGenerator.vertices U gens D width A n)
        (logSquaredRounds n) dimBits (P.rounds n) wire control :=
  address_fits_on_support U D A P n gens width ctrl dimBits wire control B dimensions
    (controls_fit U D A P n gens ctrl control C) row registered

private theorem header_polynomial {f : ℕ → ℕ} (bound : Polynomial f) :
    Polynomial (fun k => 2*Nat.clog 2 (f k+1)+1) := by
  apply poly_add _ (poly_const 1)
  apply poly_mul (poly_const 2)
  apply poly_le (poly_add bound (poly_const 1))
  intro k
  exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    (Nat.lt_pow_self (by decide : 1 < 2)).le

theorem addressWidth_polynomial {statement vertices repetitions dimBits rounds wire control : ℕ → ℕ}
    (hs : Polynomial statement) (hg : Polynomial vertices) (hj : Polynomial repetitions)
    (hd : Polynomial dimBits) (hr : Polynomial rounds) (hw : Polynomial wire) (hc : Polynomial control) :
    Polynomial (fun k => addressWidth (statement k) (vertices k) (repetitions k)
      (dimBits k) (rounds k) (wire k) (control k)) := by
  have one := poly_const 1
  have two := poly_const 2
  have scalar := poly_add (poly_add (poly_add (poly_add (poly_mul two hs) one)
    (header_polynomial hg)) (header_polynomial hj)) (poly_add (poly_mul two hd) one)
  have exchange := poly_add (poly_mul (poly_const 4) hw) two
  have edge := poly_add one (poly_add (header_polynomial hr) (poly_mul hr exchange))
  exact poly_add (poly_add scalar (poly_mul (poly_pow hg 2) edge)) (poly_add (poly_mul two hc) one)

include width in
/-- A polynomial address register covers every actually reachable row
when the protocol's primitive wire, dimension and control widths have
polynomial envelopes. -/
theorem polynomial_addresses (ctrl : ∀ k, NPRowCodec.ControlCodec (U.Control A k))
    (dimBits wire control : ℕ → ℕ) (hd : Polynomial dimBits) (hw : Polynomial wire)
    (hc : Polynomial control) (hr : Polynomial P.rounds)
    (bounds : ∀ k, WireBounds U D A P k gens (wire k))
    (dimensions : ∀ k, ∀ sample ∈ (gens A k).law.support,
      Nat.clog 2 (sample.prover.dim+1) ≤ dimBits k)
    (controls : ∀ k, ∀ row ∈ table U D A P k gens, ((ctrl k).encode row.control).length ≤ control k) :
    ∃ f : ℕ → ℕ, Polynomial f ∧ ∀ k, ∀ row ∈ table U D A P k gens,
      (NPRowCodec.address (ctrl k) row).length ≤ f k := by
  let vertices := NPGenerator.vertices U gens D width A
  let v := (OwfCommit.NPGenerator.vertexBound U gens D width A).val
  have hg : Polynomial vertices := ⟨v.1+1,v.2,fun _ => le_rfl⟩
  have hj : Polynomial logSquaredRounds :=
    ⟨1,2,fun k => by simpa only [Nat.one_mul] using logSquaredRounds_le k⟩
  refine ⟨fun k => addressWidth (gens A k).width (vertices k) (logSquaredRounds k)
    (dimBits k) (P.rounds k) (wire k) (control k),
    addressWidth_polynomial (width A) hg hj hd hr hw hc,?_⟩
  intro k row registered
  exact address_fits_on_support U D A P k gens width (ctrl k) _ _ _ (bounds k)
    (dimensions k) (controls k) row registered

end
end OwfCommit.NPCodecBounds
