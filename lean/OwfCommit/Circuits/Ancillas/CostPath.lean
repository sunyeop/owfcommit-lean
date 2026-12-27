import OwfCommit.Circuits.Ancillas.CostQuery
import OwfCommit.Circuits.Ancillas.Verifier
import OwfCommit.Circuits.Adaptive.VerifierPath

/-!
# Charging the actual source action before private outcomes are forgotten

The guarded action selects an outcome comprising a work-basis row and a
record string. These same bits drive the report, the branch cost and the
observer. We use the product and collection rules of the adaptive source
meter with the additional terminal measurement in the invocation rule.
-/
namespace OwfCommit.FreshAncilla.Family

open ClassicalInteraction GuessCircuitCost InstrumentComposition MatrixGuess
open MatrixSessionHybrid (Density)
open AdaptiveVerifierQuery (Query)
open CircuitModel (Interface)
open AdaptiveVerifier (Active inspection branch transport transport_outcomes transport_report)
open ProverInstruments (Action)
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 2600

open private OwfCommit.InstrumentComposition.pathIndex from OwfCommit.Quantum.InstrumentComposition
open private OwfCommit.InstrumentCollection.packed from OwfCommit.Quantum.InstrumentCollection
open private OwfCommit.VerifiedSimulation.Replies.failure from OwfCommit.Simulation.VerifiedSimulation

variable (A : Family)

theorem outcomes (q : Query) (p : Active A.coefficient A.degree q) :
    (A.verifier.act q).outcomes = 2^A.work ⟨q,p⟩ * 2^A.records ⟨q,p⟩ := by
  change (A.act q).outcomes = _
  rw [act,dite_eq_left p]
  exact transport_outcomes p.2 (A.measured ⟨q,p⟩)

def selection (q : Query) (i : Fin (A.verifier.act q).outcomes)
    (p : Active A.coefficient A.degree q) :=
  results (A.work ⟨q,p⟩) (A.records ⟨q,p⟩) (Fin.cast (A.outcomes q p) i)

def readout (q : Query) (i : Fin (A.verifier.act q).outcomes) : A.History q :=
  fun p => bits (A.selection q i p).1 (A.selection q i p).2

theorem readout_pair (q : Query) (p : Active A.coefficient A.degree q)
    (u : Fin (2^A.work ⟨q,p⟩)) (r : Bits (A.records ⟨q,p⟩)) :
    ∃ i, A.readout q i p = bits u r := by
  refine ⟨Fin.cast (A.outcomes q p).symm ((results _ _).symm (u,r)),?_⟩
  simp [readout,selection]

theorem readout_report (q : Query) (i : Fin (A.verifier.act q).outcomes)
    (p : Active A.coefficient A.degree q) :
    (A.verifier.act q).report i =
      SharedOpening.decodeReport (A.output ⟨q,p⟩ (A.readout q i p)) := by
  have eq : A.verifier.act q = transport p.2 (A.measured ⟨q,p⟩) := A.active ⟨q,p⟩
  have aux (S : Action Message q.round.d) (e : S = transport p.2 (A.measured ⟨q,p⟩))
      (i : Fin S.outcomes) (f : S.outcomes = (A.measured ⟨q,p⟩).outcomes) :
      S.report i = (A.measured ⟨q,p⟩).report (Fin.cast f i) := by
    subst S
    exact transport_report p.2 (A.measured ⟨q,p⟩) i
  exact aux _ eq i (A.outcomes q p)

theorem readout_charge (q : Query) (i : Fin (A.verifier.act q).outcomes)
    (p : Active A.coefficient A.degree q) :
    let x : A.Domain := ⟨q,p⟩
    let z := A.selection q i p
    A.charge q (A.readout q i) = inspection A.coefficient A.degree q +
      (A.base x + branch (A.program x) z.2 + A.work x + (A.output x (bits z.1 z.2)).length) := by
  rw [active_charge _ _ _ p]
  exact congrArg (inspection A.coefficient A.degree q + ·)
    (A.path_bits ⟨q,p⟩ (A.selection q i p).1 (A.selection q i p).2)

theorem readout_cost (q : Query) (i : Fin (A.verifier.act q).outcomes) :
    A.charge q (A.readout q i) ≤ A.unitCost q.round.size :=
  A.charge_unit q _

/-- A product on the retained register, decorated by the number of
verifier calls (including resets) and the cost along that path. -/
inductive Path (A : Family) : {d : ℕ} → Operator d → ℕ → ℕ → Prop where
  | idle (d : ℕ) : Path A (1 : Operator d) 0 0
  | sample {Ω : Type} [Fintype Ω] (μ : PMF Ω) (d : ℕ) (o : Ω)
      (j : Fin ((InstrumentComposition.sample μ d).rank o)) :
      Path A ((InstrumentComposition.sample μ d).kraus o j) 0 0
  | invoke (q : Query) (i) (j) :
      Path A ((A.verifier.act q).instrument.kraus i j) 1 (A.charge q (A.readout q i))
  | reset (J : Round) (j) :
      Path A ((OwfCommit.VerifiedSimulation.Replies.failure J.d).kraus () j) 1
        (2*Nat.clog 2 J.d + 1)
  | mul {d} {B C : Operator d} {n m t u} :
      Path A B n t → Path A C m u → Path A (C * B) (n+m) (t+u)
  | wrap (x : Message) (d : ℕ) {B : Operator (d * StatementRegister.width x)}
      {n t} (j : Fin (StatementRegister.width x)) :
      Path A B n t → Path A ((OutputChannel.discard d (StatementRegister.width x)).kraus j *
        B * CompiledViews.embed x d) n (SourceSimulator.registerCost x + t)

def Within (A : Family) (s k : ℕ) {d : ℕ} {Ω : Type} [Fintype Ω]
    (I : Instrument Ω d) : Prop :=
  ∀ o j, ∃ n t, A.Path (I.kraus o j) n t ∧ n ≤ k ∧ t ≤ n * A.unitCost s

namespace Within

variable {A : Family} {s k m d : ℕ} {Ω Ξ : Type} [Fintype Ω] [Fintype Ξ]
  {I : Instrument Ω d}

theorem mono (h : A.Within s k I) (le : k ≤ m) : A.Within s m I := by
  intro o j
  obtain ⟨n,t,p,b,q⟩ := h o j
  exact ⟨n,t,p,b.trans le,q⟩

theorem reset (A : Family) (J : Round) :
    A.Within J.size 1 (OwfCommit.VerifiedSimulation.Replies.failure J.d) := by
  intro _ j
  refine ⟨_,_,.reset J j,le_rfl,?_⟩
  rw [Nat.one_mul]
  unfold unitCost Round.size SimulatorCost.size
  omega

theorem identity (A : Family) (s d : ℕ) :
    A.Within s 0 (SequentialVerifier.identity d) :=
  fun _ _ => ⟨0,0,.idle d,le_rfl,Nat.zero_le _⟩

theorem sample (A : Family) (s : ℕ) (μ : PMF Ω) (d : ℕ) :
    A.Within s 0 (InstrumentComposition.sample μ d) :=
  fun o j => ⟨0,0,.sample μ d o j,le_rfl,Nat.zero_le _⟩

theorem branch {next : Ω → Instrument Ξ d} (h : A.Within s k I)
    (g : ∀ o, A.Within s m (next o)) : A.Within s (k+m) (thenBranch I next) := by
  intro z j
  let p := (OwfCommit.InstrumentComposition.pathIndex I next z).symm j
  obtain ⟨a,t,pl,bl,ql⟩ := h p.1 p.2.1
  obtain ⟨b,u,pr,br,qr⟩ := g p.1 z p.2.2
  exact ⟨a+b,t+u,.mul pl pr,Nat.add_le_add bl br,by rw [Nat.add_mul]; exact Nat.add_le_add ql qr⟩

theorem post (A : Family) (q : Query) (f : Fin (A.verifier.act q).outcomes → Ω) :
    A.Within q.round.size 1 (Interface.post (A.verifier.act q) f) := by
  apply branch (k := 1) (m := 0)
  · intro i j
    exact ⟨_,_,.invoke q i j,le_rfl,by rw [Nat.one_mul]; exact A.readout_cost q i⟩
  · intro i
    exact sample A _ _ _

theorem mark (z : Ξ) {B : Instrument Unit d} (h : A.Within s k B) :
    A.Within s k (InstrumentComposition.mark z B) :=
  branch (m := 0) h (fun _ => sample A s (PMF.pure z) d)

theorem mix (μ : PMF Ω) {next : Ω → Instrument Ξ d}
    (g : ∀ o, A.Within s k (next o)) : A.Within s k (InstrumentComposition.mix μ next) :=
  (branch (sample A s μ d) g).mono (by omega)

theorem collect {B : Ω → Instrument Ξ d} {sel : Ω → Ξ}
    {complete : ∀ ρ : Density d 1, (∑ i, (B i).branch (sel i) ρ.matrix).trace = 1}
    (h : ∀ i, A.Within s k (B i)) :
    A.Within s k (InstrumentCollection.collect B sel complete) := by
  intro _ j
  let p := (OwfCommit.InstrumentCollection.packed B sel).symm j
  exact h p.1 (sel p.1) p.2

theorem thenDo {B C : Instrument Unit d} (h : A.Within s k B) (g : A.Within s m C) :
    A.Within s (k+m) (SequentialVerifier.thenDo B C) := by
  intro _ j
  let p : Fin (B.rank ()) × Fin (C.rank ()) := finProdFinEquiv.symm j
  obtain ⟨a,t,pl,bl,ql⟩ := h () p.1
  obtain ⟨b,u,pr,br,qr⟩ := g () p.2
  exact ⟨a+b,t+u,.mul pl pr,Nat.add_le_add bl br,by rw [Nat.add_mul]; exact Nat.add_le_add ql qr⟩

theorem sequence (l : List (Instrument Unit d)) (h : ∀ B ∈ l, A.Within s k B) :
    A.Within s (l.length*k) (SequentialVerifier.sequence l) := by
  induction l with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    exact identity A s d
  | cons B l ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact thenDo (h B List.mem_cons_self) (ih (fun I hI => h I (List.mem_cons_of_mem _ hI)))

end Within

end
end OwfCommit.FreshAncilla.Family
