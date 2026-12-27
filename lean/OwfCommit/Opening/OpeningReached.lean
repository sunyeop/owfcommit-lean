import OwfCommit.Arguments.Provers.StreamSender
import OwfCommit.Arguments.Provers.OpeningAttack
import OwfCommit.Arguments.Provers.LocalOpening
import OwfCommit.Opening.OpeningCoinExecution

/-! Interpret opening scores on reached executions. The comparison sees
reported transitions and their retained states, so private instrument
labels can change while the wire law stays fixed. -/
namespace OwfCommit.OpeningReached
open ClassicalInteraction ProverInstruments NativeSenderOpening PrefixExecution
open HeavyParentInstrument NPOpeningAttack
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section Boot

open private OwfCommit.NPStreamSender.localRun from OwfCommit.Arguments.Provers.StreamSender
open private OwfCommit.NPOpeningAttack.branchMask OwfCommit.NPOpeningAttack.installed_score
  from OwfCommit.Arguments.Provers.OpeningAttack

variable {C : Type} {d : ℕ} (first second : Program (Option C) d) (initial : State d)
  (send : ℕ → Transcript → C → Action C d) (P : BitProtocol) (n : ℕ) (live : Transcript → Bool)

local notation "A" => NPStreamSender.circuit first initial send
local notation "B" => NPStreamSender.circuit second initial send

def bootPosition (p : Position A P n) : Position B P n := ⟨p.tape,p.transcript,p.control,p.state⟩

/-- Substitute a boot program by comparing only its measured control and
posterior at the actual initial state. The receiver tape and every live or
aborting external branch retain their full probability. -/
theorem run_boot (same : first.run initial = second.run initial) (j : ℕ) :
    (process B P n live).run j = ((process A P n live).run j).map
      (Option.map (bootPosition first second initial send P n)) := by
  cases j with
  | zero =>
    simp only [Process.run,process,PMF.map_comp]
    rfl
  | succ k =>
    rw [NPStreamSender.run_succ,NPStreamSender.run_succ,same,PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext ⟨o,ρ⟩
    cases o with
    | none =>
      change PMF.pure none = (PMF.pure none).map (Option.map (bootPosition first second initial send P n))
      exact (PMF.pure_map (Option.map (bootPosition first second initial send P n)) (none : Option (Position A P n))).symm
    | some c =>
      change (((process (NPStreamSender.localSender ρ send c) P n live).run (k+1)).map _) =
        ((((process (NPStreamSender.localSender ρ send c) P n live).run (k+1)).map _).map _)
      rw [PMF.map_comp]
      apply congrArg (PMF.map · _)
      funext p
      cases p <;> rfl

/-- The two scores after installing the same actual terminal preparation
and readout are unchanged by a boot replacement. -/
theorem install_boot_score (same : first.run initial = second.run initial) (S : OpeningTest)
    (finish : Transcript → Option C → Preparation d S.dim) (b : Bool) :
    OpeningMixture.score (test (install B S finish) P n live) P n b =
      OpeningMixture.score (test (install A S finish) P n live) P n b := by
  rw [OwfCommit.NPOpeningAttack.installed_score,OwfCommit.NPOpeningAttack.installed_score]
  rw [MarkedMass.mean_map (run A P n live) (index A P n live) _
    (run_boot first second initial send P n live same (P.rounds n))]
  apply congrArg (MarkedMass.mean (run A P n live) (index A P n live))
  funext p
  cases p <;> rfl

theorem install_boot_gap (same : first.run initial = second.run initial) (S : OpeningTest)
    (finish : Transcript → Option C → Preparation d S.dim) :
    (test (install B S finish) P n live).signedGap P n = (test (install A S finish) P n live).signedGap P n := by
  change OpeningMixture.score _ P n false - OpeningMixture.score _ P n true = _
  rw [install_boot_score first second initial send P n live same S finish false,
    install_boot_score first second initial send P n live same S finish true]
  rfl

end Boot

section MeasuredBoot

open ArgumentReduction RelationExecution

variable {K : ReductionModel} {R : Relation} (U : Family R) (D : WitnessPreservingReduction K R)
  (A : U.Program) (P : BitProtocol) (n : ℕ) (gens : U.Program → ℕ → NPGenerator.Generator R)
  (lengths : ∀ A, ∃ c k : ℕ, ∀ n, (gens A n).width ≤ c*(n+1)^k)

/-- The prefix uses the measured finite-alphabet fair-coin programs and
the exact same prover and public selected-edge wire as the native boot. -/
def measuredCommit : Circuit :=
  NPStreamSender.circuit (OpeningCoinExecution.source U D A P n gens lengths) (gens A n).initial
    (NPStreamControl.send U A P n)

theorem measuredBoot_score (S : OpeningTest)
    (finish : Transcript → Option (NPStreamSource.Frame (U.Control A n)) → Preparation (gens A n).memory S.dim)
    (live : Transcript → Bool) (b : Bool) :
    OpeningMixture.score (test (install (measuredCommit U D A P n gens lengths) S finish) P n live) P n b =
      OpeningMixture.score (test (install (NPStreamWire.uniformCircuit U D A P n gens lengths) S finish)
        P n live) P n b :=
  install_boot_score _ _ _ _ P n live
    (OpeningCoinExecution.source_run U D A P n gens lengths (gens A n).initial).symm S finish b

end MeasuredBoot

private theorem bind_congr_support {X Y : Type} (μ : PMF X) {f g : X → PMF Y}
    (same : ∀ x ∈ μ.support, f x = g x) : μ.bind f = μ.bind g := by
  rw [← PMF.bindOnSupport_eq_bind μ f, ← PMF.bindOnSupport_eq_bind μ g]
  exact congrArg (PMF.bindOnSupport μ) (funext fun x => funext (same x))

section Transport

variable {C B : Circuit} {P : BitProtocol} {n : ℕ} {live : Transcript → Bool}

/-- A transport of the reported measurements. The comparison uses the
native run law on reached inputs, including the probability of abort
and the reported posterior state. No underlying label correspondence is
required. -/
structure Transport (C B : Circuit) (P : BitProtocol) (n : ℕ) (live : Transcript → Bool) where
  control : C.Control → B.Control
  state : State C.memory → State B.memory
  initial : B.initial = state C.initial
  start : B.control = control C.control
  send : ∀ j p, Reached C P n live j p →
    (B.send j p.transcript (control p.control)).run (state p.state) =
      ((C.send j p.transcript p.control).run p.state).map (Option.map fun (m,c,ρ) => (m,control c,state ρ))

namespace Transport

variable (T : Transport C B P n live)

def position (p : Position C P n) : Position B P n := ⟨p.tape,p.transcript,T.control p.control,T.state p.state⟩

private theorem step (j : ℕ) (p : Position C P n) (reached : Reached C P n live j p) :
    (process B P n live).step j (T.position p) =
      ((process C P n live).step j p).map (Option.map T.position) := by
  change (((B.send j p.transcript (T.control p.control)).run (T.state p.state)).map _) = _
  rw [T.send j p reached,PMF.map_comp]
  change _ = (((C.send j p.transcript p.control).run p.state).map _).map _
  rw [PMF.map_comp]
  apply congrArg (PMF.map · _)
  funext out
  rcases out with _ | ⟨m,c,ρ⟩
  · rfl
  · simp [position,Function.comp_apply,reply,exchange,apply_ite]

theorem run (j : ℕ) : (process B P n live).run j =
    ((process C P n live).run j).map (Option.map T.position) := by
  induction j with
  | zero =>
    simp only [Process.run,process,PMF.map_comp]
    apply congrArg (PMF.map · _)
    funext tape
    simp [NativeSenderOpening.start,position,T.initial,T.start,Function.comp_apply]
  | succ j ih =>
    rw [Process.run,Process.run,ih,PMF.bind_map,PMF.map_bind]
    apply bind_congr_support
    intro o mem
    rcases o with _ | p
    · simp [Function.comp_apply,Process.advance,PMF.pure_map]
    · exact T.step j p ((reached_iff_support C P n live j p).mpr mem)

theorem score_of_terminal (b : Bool)
    (terminal : ∀ p, Reached C P n live (P.rounds n) p →
      OpeningMixture.score (localTest B P n (T.position p)) P n b = OpeningMixture.score (localTest C P n p) P n b) :
    OpeningMixture.score (test B P n live) P n b = OpeningMixture.score (test C P n live) P n b := by
  rw [NativeSenderOpening.score_test,NativeSenderOpening.score_test]
  change MarkedMass.mean (NativeSenderOpening.run B P n live) (index B P n live)
      (fun o => OpeningMixture.score (endTest B P n o) P n b) =
    MarkedMass.mean (NativeSenderOpening.run C P n live) (index C P n live)
      (fun o => OpeningMixture.score (endTest C P n o) P n b)
  rw [MarkedMass.mean_map _ (index C P n live) _ (T.run (P.rounds n))]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (ProverResponseLaw.prefixWeight (NativeSenderOpening.run C P n live) (index C P n live) i * ·)
  have mem := ((index C P n live) i).property
  rcases outcome : ((index C P n live) i).val with _ | p
  · rfl
  · rw [outcome] at mem
    exact terminal p ((reached_iff_support C P n live (P.rounds n) p).mpr mem)

end Transport

/-- Check the final operations only at a reached pair and on their actual
private states. The embedding may depend on the pair. -/
structure TerminalEncoding (p : Position C P n) (q : Position B P n) where
  output : Fin C.output ↪ Fin B.output
  density : (B.prepare q.transcript q.control).apply q.state.density =
    CHVBranchTransport.embed (ProverResponseLaw.insert output) ((C.prepare p.transcript p.control).apply p.state.density)
  bit : ∀ i, B.bit q.transcript q.control (output i) = C.bit p.transcript p.control i
  verify : ∀ i, P.verify n q.transcript (B.bit q.transcript q.control (output i)) (B.witness q.transcript q.control (output i)) =
    P.verify n p.transcript (C.bit p.transcript p.control i) (C.witness p.transcript p.control i)
  effect : readEffect (B.distinguish q.transcript q.control) true * ProverResponseLaw.insert output =
    ProverResponseLaw.insert output * readEffect (C.distinguish p.transcript p.control) true

theorem TerminalEncoding.score {p : Position C P n} {q : Position B P n} (E : TerminalEncoding p q) (b : Bool) :
    OpeningMixture.score (localTest B P n q) P n b = OpeningMixture.score (localTest C P n p) P n b := by
  rw [← NPLocalOpening.openingTest_score,← NPLocalOpening.openingTest_score]
  change NPLocalOpening.armScore (readEffect (B.distinguish q.transcript q.control) true)
    (fun i => P.verify n q.transcript (B.bit q.transcript q.control i) (B.witness q.transcript q.control i))
    (B.bit q.transcript q.control) b ((B.prepare q.transcript q.control).apply q.state.density) = _
  rw [E.density]
  exact NPLocalOpening.armScore_push E.output _ _ E.effect _ _ _ _ E.verify E.bit _ _

theorem Transport.score (T : Transport C B P n live)
    (terminal : ∀ p, Reached C P n live (P.rounds n) p → Nonempty (TerminalEncoding p (T.position p))) (b : Bool) :
    OpeningMixture.score (test B P n live) P n b = OpeningMixture.score (test C P n live) P n b := by
  apply T.score_of_terminal b
  intro p hp
  obtain ⟨E⟩ := terminal p hp
  exact E.score b

theorem Transport.signedGap (T : Transport C B P n live)
    (terminal : ∀ p, Reached C P n live (P.rounds n) p → Nonempty (TerminalEncoding p (T.position p))) :
    (test B P n live).signedGap P n = (test C P n live).signedGap P n := by
  change OpeningMixture.score _ P n false - OpeningMixture.score _ P n true = _
  rw [T.score terminal false,T.score terminal true]
  rfl

end Transport

section Replace

variable (C : Circuit) (send' : ℕ → Transcript → C.Control → Action C.Control C.memory)
  (P : BitProtocol) (n : ℕ) (live : Transcript → Bool)

def replaceSend : Circuit := { C with send := send' }

def replaceSend_transport (same : ∀ j (p : Position C P n), Reached C P n live j p →
    (send' j p.transcript p.control).run p.state = (C.send j p.transcript p.control).run p.state) :
    Transport C (replaceSend C send') P n live where
  control := id
  state := id
  initial := rfl
  start := rfl
  send j p reached := by
    change (send' j p.transcript p.control).run p.state = _
    rw [same j p reached]
    have identity : (Option.map fun (m,c,ρ) => (m,id c,id ρ)) =
        (id : Option (Message × C.Control × State C.memory) → _) := by
      funext o
      rcases o with _ | ⟨_,_,_⟩ <;> rfl
    rw [identity,PMF.map_id]

theorem replaceSend_score (same : ∀ j (p : Position C P n), Reached C P n live j p →
    (send' j p.transcript p.control).run p.state = (C.send j p.transcript p.control).run p.state)
    (b : Bool) : OpeningMixture.score (test (replaceSend C send') P n live) P n b =
      OpeningMixture.score (test C P n live) P n b := by
  apply (replaceSend_transport C send' P n live same).score_of_terminal b
  intros
  rfl

theorem replaceSend_gap (same : ∀ j (p : Position C P n), Reached C P n live j p →
    (send' j p.transcript p.control).run p.state = (C.send j p.transcript p.control).run p.state) :
    (test (replaceSend C send') P n live).signedGap P n = (test C P n live).signedGap P n := by
  change OpeningMixture.score _ P n false - OpeningMixture.score _ P n true = _
  rw [replaceSend_score C send' P n live same false,replaceSend_score C send' P n live same true]
  rfl

end Replace

section Coupling

open private OwfCommit.NativeSenderOpening.run_finite from OwfCommit.Binding.NativeSenderOpening

/-- A joint law with the prescribed marginals. The relation is needed
only on events with positive joint mass. -/
structure Coupling {X Y : Type} (μ : PMF X) (ν : PMF Y) (rel : X → Y → Prop) where
  law : PMF (X × Y)
  source : law.map Prod.fst = μ
  target : law.map Prod.snd = ν
  agrees : ∀ z ∈ law.support, rel z.1 z.2

namespace Coupling

variable {X Y X' Y' : Type} {μ : PMF X} {ν : PMF Y} {rel : X → Y → Prop}
  (H : Coupling μ ν rel)

theorem source_mem (z : X × Y) (mem : z ∈ H.law.support) : z.1 ∈ μ.support := by
  rw [← H.source]
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z,mem,rfl⟩

theorem target_mem (z : X × Y) (mem : z ∈ H.law.support) : z.2 ∈ ν.support := by
  rw [← H.target]
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z,mem,rfl⟩

def map (f : X → X') (g : Y → Y') (same : X' → Y' → Prop)
    (congruent : ∀ x y, rel x y → same (f x) (g y)) : Coupling (μ.map f) (ν.map g) same where
  law := H.law.map (fun z => (f z.1,g z.2))
  source := by rw [PMF.map_comp,show Prod.fst ∘ (fun z : X × Y => (f z.1,g z.2)) = f ∘ Prod.fst from rfl,
    ← PMF.map_comp,H.source]
  target := by rw [PMF.map_comp,show Prod.snd ∘ (fun z : X × Y => (f z.1,g z.2)) = g ∘ Prod.snd from rfl,
    ← PMF.map_comp,H.target]
  agrees := by
    intro z mem
    obtain ⟨w,inLaw,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp mem
    exact congruent w.1 w.2 (H.agrees w inLaw)

def bind (f : X → PMF X') (g : Y → PMF Y') (same : X' → Y' → Prop)
    (localLaw : ∀ z ∈ H.law.support, Coupling (f z.1) (g z.2) same) :
    Coupling (μ.bind f) (ν.bind g) same := by
  classical
  let next (z : X × Y) := if h : z ∈ H.law.support then (localLaw z h).law
    else (f z.1).bind (fun x => (g z.2).map (fun y => (x,y)))
  refine ⟨H.law.bind next, ?_, ?_, ?_⟩
  · rw [PMF.map_bind]
    calc
      _ = H.law.bind (f ∘ Prod.fst) := bind_congr_support _ (fun z hz => by
        simpa only [next,dite_eq_left hz,Function.comp_apply] using (localLaw z hz).source)
      _ = (H.law.map Prod.fst).bind f := (PMF.bind_map _ _ _).symm
      _ = _ := congrArg (·.bind f) H.source
  · rw [PMF.map_bind]
    calc
      _ = H.law.bind (g ∘ Prod.snd) := bind_congr_support _ (fun z hz => by
        simpa only [next,dite_eq_left hz,Function.comp_apply] using (localLaw z hz).target)
      _ = (H.law.map Prod.snd).bind g := (PMF.bind_map _ _ _).symm
      _ = _ := congrArg (·.bind g) H.target
  · intro out mem
    obtain ⟨z,hz,ho⟩ := (PMF.mem_support_bind_iff H.law next out).mp mem
    exact (localLaw z hz).agrees out (by simpa only [next,dite_eq_left hz] using ho)

end Coupling

/-- Output `none` is absorbing and must be paired with `none`. -/
def lift {X Y : Type} (rel : X → Y → Prop) : Option X → Option Y → Prop
  | none, none => True
  | some x, some y => rel x y
  | _, _ => False

structure ProcessCoupling {X Y : Type} (A : Process X) (B : Process Y) (rel : X → Y → Prop) where
  initial : Coupling A.initial B.initial rel
  step : ∀ j x y, some x ∈ (A.run j).support → rel x y →
    Coupling (A.step j x) (B.step j y) (lift rel)

namespace ProcessCoupling

variable {X Y : Type} {A : Process X} {B : Process Y} {rel : X → Y → Prop} (S : ProcessCoupling A B rel)

def run (j : ℕ) : Coupling (A.run j) (B.run j) (lift rel) := by
  induction j with
  | zero => exact S.initial.map some some (lift rel) (fun _ _ h => h)
  | succ j ih =>
    apply ih.bind (A.advance j) (B.advance j) (lift rel)
    rintro ⟨a,b⟩ mem
    have aligned := ih.agrees (a,b) mem
    have source := ih.source_mem (a,b) mem
    cases a <;> cases b
    · refine ⟨PMF.pure (none,none), ?_, ?_, ?_⟩
      · simp [Process.advance,PMF.pure_map]
      · simp [Process.advance,PMF.pure_map]
      · intro z hz
        obtain rfl := PMF.mem_support_pure_iff _ _ |>.mp hz
        trivial
    · exact False.elim aligned
    · exact False.elim aligned
    · exact S.step j _ _ source aligned

end ProcessCoupling

variable {C B : Circuit} {P : BitProtocol} {n : ℕ} {live : Transcript → Bool}
  {rel : Position C P n → Position B P n → Prop}

def PositionMatch (privateMatch : C.Control → State C.memory → B.Control → State B.memory → Prop)
    (p : Position C P n) (q : Position B P n) : Prop :=
  p.tape = q.tape ∧ p.transcript = q.transcript ∧ privateMatch p.control p.state q.control q.state

def ReportMatch (privateMatch : C.Control → State C.memory → B.Control → State B.memory → Prop)
    (x : Message × C.Control × State C.memory) (y : Message × B.Control × State B.memory) : Prop :=
  x.1 = y.1 ∧ privateMatch x.2.1 x.2.2 y.2.1 y.2.2

private theorem reply_matches (privateMatch : C.Control → State C.memory → B.Control → State B.memory → Prop)
    (p : Position C P n) (q : Position B P n) (aligned : PositionMatch privateMatch p q)
    (x : Option (Message × C.Control × State C.memory)) (y : Option (Message × B.Control × State B.memory))
    (reports : lift (ReportMatch privateMatch) x y) :
    lift (PositionMatch privateMatch) (reply C P n live p x) (reply B P n live q y) := by
  rcases x with _ | ⟨m,a,ρ⟩ <;> rcases y with _ | ⟨m',b,σ⟩
  · trivial
  · exact False.elim reports
  · exact False.elim reports
  · obtain ⟨rfl,states⟩ := reports
    have same : exchange C P n p m = exchange B P n q m := by simp [exchange,aligned.1,aligned.2.1]
    by_cases valid : live (exchange B P n q m) = true
    · simpa only [reply,same,valid,ite_true,lift,PositionMatch] using And.intro aligned.1 (And.intro same states)
    · simp only [reply,same,valid,Bool.false_eq_true,ite_false,lift]

/-- Couple the actual measured sends at reached pairs. The same receiver
tape, public exchange and stop test then give coupled process steps. -/
def ProcessCoupling.ofReports (privateMatch : C.Control → State C.memory → B.Control → State B.memory → Prop)
    (initial : privateMatch C.control C.initial B.control B.initial)
    (send : ∀ j (p : Position C P n) (q : Position B P n), Reached C P n live j p →
      PositionMatch privateMatch p q → Coupling ((C.send j p.transcript p.control).run p.state)
        ((B.send j q.transcript q.control).run q.state) (lift (ReportMatch privateMatch))) :
    ProcessCoupling (process C P n live) (process B P n live) (PositionMatch privateMatch) where
  initial :=
    { law := (PMF.uniformOfFintype (Bits (P.receiverCoins n))).map
        (fun tape => (start C P n tape,start B P n tape))
      source := by simp only [PMF.map_comp,process]; rfl
      target := by simp only [PMF.map_comp,process]; rfl
      agrees := by
        intro z mem
        obtain ⟨tape,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp mem
        exact ⟨rfl,rfl,initial⟩ }
  step j p q src aligned :=
    (send j p q ((reached_iff_support C P n live j p).mpr src) aligned).map
      (reply C P n live p) (reply B P n live q) (lift (PositionMatch privateMatch))
      (reply_matches privateMatch p q aligned)

/-- This variant allows either simulator to split a reached state into
multiple related labelled positions. The terminal check is performed on
the pairs that actually occur. -/
theorem coupled_score (S : ProcessCoupling (process C P n live) (process B P n live) rel)
    (terminal : ∀ p q, Reached C P n live (P.rounds n) p → rel p q → Nonempty (TerminalEncoding p q))
    (b : Bool) : OpeningMixture.score (test B P n live) P n b = OpeningMixture.score (test C P n live) P n b := by
  let J := S.run (P.rounds n)
  have finite : J.law.support.Finite := ((OwfCommit.NativeSenderOpening.run_finite C P n live (P.rounds n)).prod
    (OwfCommit.NativeSenderOpening.run_finite B P n live (P.rounds n))).subset
      (fun z mem => ⟨J.source_mem z mem,J.target_mem z mem⟩)
  let _ := finite.fintype
  let e := (Fintype.equivFin J.law.support).symm
  rw [NativeSenderOpening.score_test,NativeSenderOpening.score_test]
  change MarkedMass.mean (NativeSenderOpening.run B P n live) (index B P n live)
      (fun o => OpeningMixture.score (endTest B P n o) P n b) =
    MarkedMass.mean (NativeSenderOpening.run C P n live) (index C P n live)
      (fun o => OpeningMixture.score (endTest C P n o) P n b)
  rw [MarkedMass.mean_map J.law e Prod.snd J.target.symm,MarkedMass.mean_map J.law e Prod.fst J.source.symm]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (ProverResponseLaw.prefixWeight J.law e i * ·)
  change OpeningMixture.score (endTest B P n (e i).val.2) P n b =
    OpeningMixture.score (endTest C P n (e i).val.1) P n b
  have aligned := J.agrees (e i).val (e i).property
  have source := J.source_mem (e i).val (e i).property
  generalize hp : (e i).val.1 = p' at aligned source ⊢
  generalize hq : (e i).val.2 = q' at aligned ⊢
  cases p' <;> cases q'
  · rfl
  · exact False.elim aligned
  · exact False.elim aligned
  · rename_i p' q'
    obtain ⟨encoded⟩ := terminal p' q' ((reached_iff_support C P n live (P.rounds n) p').mpr source) aligned
    exact encoded.score b

theorem coupled_gap (S : ProcessCoupling (process C P n live) (process B P n live) rel)
    (terminal : ∀ p q, Reached C P n live (P.rounds n) p → rel p q → Nonempty (TerminalEncoding p q)) :
    (test B P n live).signedGap P n = (test C P n live).signedGap P n := by
  change OpeningMixture.score _ P n false - OpeningMixture.score _ P n true = _
  rw [coupled_score S terminal false,coupled_score S terminal true]
  rfl

end Coupling

end
end OwfCommit.OpeningReached
