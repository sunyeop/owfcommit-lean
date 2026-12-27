import OwfCommit.Circuits.Participants.VerifierCostCall
import OwfCommit.Circuits.Uniform.NetworkViews
import OwfCommit.Simulation.SourceSimulator

/-!
# Charging a path of the real instrument

The index in a Kraus family specifies all the intermediate classical
choices, including measured labels. Sequential composition concatenates
their charges. A classical mixture uses the charge of the chosen arm.
The prover's private samples and the bookkeeping labels of the instrument
are outside the verifier's bill.
-/
namespace OwfCommit.CircuitVerifierCost

open ClassicalInteraction GuessCircuitCost InstrumentComposition MatrixGuess VerifiedSimulation
open MatrixSessionHybrid (Density)
open CircuitModel (Network)
open CircuitSelector (Tables Source)
open AdaptiveVerifierQuery (Query)
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 2600

open private OwfCommit.InstrumentComposition.pathIndex from OwfCommit.Quantum.InstrumentComposition
open private OwfCommit.InstrumentCollection.packed from OwfCommit.Quantum.InstrumentCollection
open private OwfCommit.VerifiedSimulation.Replies.failure from OwfCommit.Simulation.VerifiedSimulation

inductive Event where
  | reply (q : Query)
  | challenge (q : Query)
  | terminal (q : Query)
  | reset (J : Round)
  | register (x : Message)

def Event.size : Event → Option ℕ
  | .reply q | .challenge q | .terminal q => some q.round.size
  | .reset J => some J.size
  | .register _ => none

def Event.work (B : Network) (T : Tables) : Event → ℕ
  | .reply q | .challenge q | .terminal q => callCost B T q.round.size q.round.d q.encode
  | .reset J => 2*Nat.clog 2 J.d + 1
  | .register x => SourceSimulator.registerCost x

def cost (B : Network) (T : Tables) (l : List Event) := (l.map (Event.work B T)).sum

theorem event_bound (B : Network) (T : Tables) {s : ℕ} (e : Event) (h : e.size = some s) :
    e.work B T ≤ unitCost B T s := by
  cases e with
  | reply q | challenge q | terminal q =>
    obtain rfl := Option.some.inj h
    exact call_bound ..
  | reset J =>
    obtain rfl := Option.some.inj h
    change 2*Nat.clog 2 J.d + 1 ≤ unitCost B T J.size
    unfold unitCost Round.size SimulatorCost.size
    omega
  | register => contradiction

theorem cost_bound (B : Network) (T : Tables) {s : ℕ} (l : List Event)
    (h : ∀ e ∈ l, e.size = some s) : cost B T l ≤ l.length * unitCost B T s := by
  induction l with
  | nil => simp [cost]
  | cons e l ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    change (Event.work B T e + cost B T l) ≤ _
    exact Nat.add_le_add (event_bound B T e (h e List.mem_cons_self))
      (ih (fun f hf => h f (List.mem_cons_of_mem _ hf)))

/-- The operator on the retained register follows the actual sequence of
chosen Kraus operations, including a final abort, delivery or reset. -/
inductive Path (B : Network) : {d : ℕ} → Operator d → List Event → Prop where
  | idle (d : ℕ) : Path B (1 : Operator d) []
  | sample {Ω : Type} [Fintype Ω] (μ : PMF Ω) (d : ℕ) (o : Ω)
      (j : Fin ((InstrumentComposition.sample μ d).rank o)) :
      Path B ((InstrumentComposition.sample μ d).kraus o j) []
  | reply (q : Query) (o) (j) :
      Path B (((B.denote.retime q.round.size).reply q).kraus o j) [.reply q]
  | challenge (q : Query) (o) (j) :
      Path B (((B.denote.retime q.round.size).challenge q).kraus o j) [.challenge q]
  | terminal (q : Query) (j) :
      Path B (((B.denote.retime q.round.size).terminal q).kraus () j) [.terminal q]
  | reset (J : Round) (j) :
      Path B ((OwfCommit.VerifiedSimulation.Replies.failure J.d).kraus () j) [.reset J]
  | mul {d} {A C : Operator d} {l t} :
      Path B A l → Path B C t → Path B (C * A) (l ++ t)
  | wrap (x : Message) (d : ℕ) {A : Operator (d * StatementRegister.width x)}
      {l} (j : Fin (StatementRegister.width x)) :
      Path B A l → Path B ((OutputChannel.discard d (StatementRegister.width x)).kraus j *
        A * CompiledViews.embed x d) (.register x :: l)

def Within (B : Network) (s k : ℕ) {d : ℕ} {Ω : Type} [Fintype Ω]
    (I : Instrument Ω d) : Prop :=
  ∀ o j, ∃ l, Path B (I.kraus o j) l ∧ l.length ≤ k ∧ ∀ e ∈ l, e.size = some s

namespace Within

variable {B : Network} {s k m d : ℕ} {Ω Ξ : Type} [Fintype Ω] [Fintype Ξ]
  {I : Instrument Ω d}

theorem mono (h : Within B s k I) (le : k ≤ m) : Within B s m I := by
  intro o j
  obtain ⟨l,p,b,q⟩ := h o j
  exact ⟨l,p,b.trans le,q⟩

theorem time (h : Within B s k I) (T : Tables) (o) (j) :
    ∃ l, Path B (I.kraus o j) l ∧ l.length ≤ k ∧ cost B T l ≤ k * unitCost B T s := by
  obtain ⟨l,p,b,q⟩ := h o j
  exact ⟨l,p,b,(cost_bound B T l q).trans (Nat.mul_le_mul_right _ b)⟩

theorem reply (B : Network) (q : Query) :
    Within B q.round.size 1 ((B.denote.retime q.round.size).reply q) :=
  fun o j => ⟨[.reply q],.reply q o j,le_rfl,by simp [Event.size]⟩

theorem challenge (B : Network) (q : Query) :
    Within B q.round.size 1 ((B.denote.retime q.round.size).challenge q) :=
  fun o j => ⟨[.challenge q],.challenge q o j,le_rfl,by simp [Event.size]⟩

theorem terminal (B : Network) (q : Query) :
    Within B q.round.size 1 ((B.denote.retime q.round.size).terminal q) :=
  fun _ j => ⟨[.terminal q],.terminal q j,le_rfl,by simp [Event.size]⟩

theorem reset (B : Network) (J : Round) :
    Within B J.size 1 (OwfCommit.VerifiedSimulation.Replies.failure J.d) :=
  fun _ j => ⟨[.reset J],.reset J j,le_rfl,by simp [Event.size]⟩

theorem identity (B : Network) (s d : ℕ) :
    Within B s 0 (SequentialVerifier.identity d) :=
  fun _ _ => ⟨[],.idle d,le_rfl,by simp⟩

theorem sample (B : Network) (s : ℕ) (μ : PMF Ω) (d : ℕ) :
    Within B s 0 (InstrumentComposition.sample μ d) :=
  fun o j => ⟨[],.sample μ d o j,le_rfl,by simp⟩

theorem branch {next : Ω → Instrument Ξ d} (h : Within B s k I)
    (g : ∀ o, Within B s m (next o)) : Within B s (k+m) (thenBranch I next) := by
  intro z j
  let p := (OwfCommit.InstrumentComposition.pathIndex I next z).symm j
  obtain ⟨l,pl,bl,ql⟩ := h p.1 p.2.1
  obtain ⟨t,pt,bt,qt⟩ := g p.1 z p.2.2
  exact ⟨l ++ t,.mul pl pt,by rw [List.length_append]; exact Nat.add_le_add bl bt,
    by simp only [List.forall_mem_append]; exact ⟨ql,qt⟩⟩

theorem mark (z : Ξ) {A : Instrument Unit d} (h : Within B s k A) :
    Within B s k (InstrumentComposition.mark z A) :=
  branch (m := 0) h (fun _ => sample B s (PMF.pure z) d)

theorem mix (μ : PMF Ω) {next : Ω → Instrument Ξ d}
    (g : ∀ o, Within B s k (next o)) : Within B s k (InstrumentComposition.mix μ next) :=
  (branch (sample B s μ d) g).mono (by omega)

theorem collect {A : Ω → Instrument Ξ d} {sel : Ω → Ξ}
    {complete : ∀ ρ : Density d 1, (∑ i, (A i).branch (sel i) ρ.matrix).trace = 1}
    (h : ∀ i, Within B s k (A i)) :
    Within B s k (InstrumentCollection.collect A sel complete) := by
  intro _ j
  let p := (OwfCommit.InstrumentCollection.packed A sel).symm j
  exact h p.1 (sel p.1) p.2

theorem thenDo {A C : Instrument Unit d} (h : Within B s k A) (g : Within B s m C) :
    Within B s (k+m) (SequentialVerifier.thenDo A C) := by
  intro _ j
  let p : Fin (A.rank ()) × Fin (C.rank ()) := finProdFinEquiv.symm j
  obtain ⟨l,pl,bl,ql⟩ := h () p.1
  obtain ⟨t,pt,bt,qt⟩ := g () p.2
  exact ⟨l ++ t,.mul pl pt,by rw [List.length_append]; exact Nat.add_le_add bl bt,
    by simp only [List.forall_mem_append]; exact ⟨ql,qt⟩⟩

theorem sequence (l : List (Instrument Unit d)) (h : ∀ A ∈ l, Within B s k A) :
    Within B s (l.length*k) (SequentialVerifier.sequence l) := by
  induction l with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    exact identity B s d
  | cons A l ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact thenDo (h A List.mem_cons_self) (ih (fun I hI => h I (List.mem_cons_of_mem _ hI)))

end Within
end
end OwfCommit.CircuitVerifierCost
