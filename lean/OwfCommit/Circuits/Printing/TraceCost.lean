import OwfCommit.Circuits.Printing.Verifier
import OwfCommit.Circuits.Printing.Panel
import OwfCommit.Circuits.Ancillas.CostEndpoint

/-!
# Generation and gate access on the actual verifier Kraus paths

A scheduled verifier is allowed to choose each public query using its
earlier results. Every active invocation prints and reads the circuit
at the length of this particular query. The causal path records exactly
the chosen outcome and charges for printing the native gate list even
if the implementation could cache it across calls.
-/
namespace OwfCommit.PrintedCircuit.Static

open ClassicalInteraction GuessCircuitCost
open AdaptiveVerifierQuery (Query)
open AdaptiveVerifier (Active active_iff inspection ceiling ceiling_poly dominates)
open WordAlgorithmGrowth (Poly self)
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 410000
set_option maxRecDepth 3000

open private OwfCommit.VerifiedSimulation.Replies.failure from OwfCommit.Simulation.VerifiedSimulation

namespace Panel
variable {F : Family} (G : Panel F)

def run (n : ℕ) := n + G.charge n

theorem run_poly : Poly id G.run := (self id).add G.polynomial

def cap : ℕ → ℕ := ceiling G.run_poly

theorem cap_poly : Poly id G.cap := ceiling_poly G.run_poly

theorem mono : Monotone G.cap := by
  intro x y le
  unfold cap ceiling
  gcongr

theorem covers {n t : ℕ} (le : n ≤ t) : G.run n ≤ G.cap t :=
  (dominates G.run_poly n).trans (G.mono le)

end Panel

namespace Verifier
variable (V : Verifier) (G : Panel V.circuit)

open CircuitDefer (Queries)
open AdaptiveVerifier (input)

def encoder : AdaptiveVerifier.Control AdaptiveVerifier.size input
    (V.form.word (c := V.coefficient) (k := V.degree)) :=
  Classical.choice (AdaptiveVerifier.Control.exists_of (V.form.writes _ _))

def observer : AdaptiveVerifier.Control
    (fun i : Queries V.extra => AdaptiveVerifier.size i.1)
    (appended V.form.word V.extra) (fun i => V.out i.1 i.2) :=
  Classical.choice (AdaptiveVerifier.Control.exists_of V.reader)

/-- Raw queries are already available and their observer is in the
adaptive charge. For framed and padded queries charge both the encoder and a
reader on the framed tape, on every outcome. -/
def setup (x : V.Domain) :=
  match V.form with
  | .direct => 0
  | .framed | .padded => V.encoder.clock (AdaptiveVerifier.size x) +
      V.observer.clock (AdaptiveVerifier.size x)

def time (n : ℕ) := G.run n + (V.encoder.clock n + V.observer.clock n)

theorem time_poly : Poly id (V.time G) :=
  G.run_poly.add (V.encoder.poly.add V.observer.poly)

def reserve := ceiling (V.time_poly G)

theorem reserve_poly : Poly id (V.reserve G) := ceiling_poly _

theorem reserve_mono : Monotone (V.reserve G) := by
  intro x y le
  unfold reserve ceiling
  gcongr

theorem setup_le (x : V.Domain) :
    V.setup x ≤ V.encoder.clock (V.form.word x).length +
      V.observer.clock (V.form.word x).length := by
  have bound (f : Form) :
      (match f with
      | .direct => 0
      | .framed | .padded => V.encoder.clock (AdaptiveVerifier.size x) +
          V.observer.clock (AdaptiveVerifier.size x)) ≤
        V.encoder.clock (f.word x).length + V.observer.clock (f.word x).length := by
    cases f with
    | direct => exact Nat.zero_le _
    | framed =>
      have le := Form.clock_le x
      simp only [AdaptiveVerifier.Control.clock,AdaptiveVerifier.limit]
      gcongr
    | padded =>
      have le := Form.padded_le x
      simp only [AdaptiveVerifier.Control.clock,AdaptiveVerifier.limit]
      gcongr
  exact bound V.form

def extraCost (q : Query) :=
  if ok : Active V.coefficient V.degree q then
    let x : V.Domain := ⟨q,ok⟩
    G.run (V.form.word x).length + V.setup x
  else 0

theorem extra_le (q : Query) (h : V.adaptive.History q) :
    V.extraCost G q ≤ V.adaptive.charge q h * V.reserve G (V.adaptive.charge q h) := by
  rw [extraCost]
  split
  · rename_i ok
    let x : V.Domain := ⟨q,ok⟩
    have L : (V.form.word x).length ≤ V.extra x := by
      unfold extra Family.extra
      omega
    have b : inspection V.coefficient V.degree q + V.extra x ≤ V.adaptive.charge q h := by
      rw [V.adaptive.active_charge q h ok]
      apply Nat.add_le_add_left
      unfold FreshAncilla.Family.path
      apply le_trans _ (Nat.le_add_right _ _)
      exact Nat.le_add_left _ _
    have Z : 0 < inspection V.coefficient V.degree q := by unfold inspection; omega
    have U := (dominates (V.time_poly G) (V.form.word x).length).trans
      (V.reserve_mono G (show (V.form.word x).length ≤ V.adaptive.charge q h by omega))
    exact ((Nat.add_le_add_left (V.setup_le x) _).trans U).trans (Nat.le_mul_of_pos_left _ (by omega))
  · exact Nat.zero_le _

inductive Trace (V : Verifier) (G : Panel V.circuit) :
    {d : ℕ} → Operator d → ℕ → ℕ → ℕ → Prop where
  | idle (d : ℕ) : Trace V G (1 : Operator d) 0 0 0
  | sample {Ω : Type} [Fintype Ω] (μ : PMF Ω) (d : ℕ) (o : Ω)
      (j : Fin ((InstrumentComposition.sample μ d).rank o)) :
      Trace V G ((InstrumentComposition.sample μ d).kraus o j) 0 0 0
  | invoke (q : Query) (i) (j) :
      Trace V G ((V.adaptive.verifier.act q).instrument.kraus i j) 1
        (V.adaptive.charge q (V.adaptive.readout q i)) (V.extraCost G q)
  | reset (J : Round) (j) :
      Trace V G ((OwfCommit.VerifiedSimulation.Replies.failure J.d).kraus () j) 1
        (2*Nat.clog 2 J.d + 1) 0
  | mul {d} {B C : Operator d} {n m t u a b} :
      Trace V G B n t a → Trace V G C m u b → Trace V G (C * B) (n+m) (t+u) (a+b)
  | wrap (x : Message) (d : ℕ) {B : Operator (d * StatementRegister.width x)}
      {n t a} (j : Fin (StatementRegister.width x)) :
      Trace V G B n t a → Trace V G ((OutputChannel.discard d (StatementRegister.width x)).kraus j *
        B * CompiledViews.embed x d) n (SourceSimulator.registerCost x + t) a

theorem track {d n t : ℕ} {K : Operator d} (h : V.adaptive.Path K n t) :
    ∃ a, V.Trace G K n t a ∧ a ≤ t * V.reserve G t := by
  induction h with
  | idle d => exact ⟨0,.idle d,Nat.zero_le _⟩
  | sample μ d o j => exact ⟨0,.sample μ d o j,Nat.zero_le _⟩
  | invoke q i j => exact ⟨_,.invoke q i j,V.extra_le G q _⟩
  | reset J j => exact ⟨0,.reset J j,Nat.zero_le _⟩
  | @mul d B C n m t u _ _ l r =>
    obtain ⟨a,p,f⟩ := l
    obtain ⟨b,q,k⟩ := r
    refine ⟨a+b,.mul p q,?_⟩
    rw [Nat.add_mul]
    exact Nat.add_le_add (f.trans (Nat.mul_le_mul_left _ (V.reserve_mono G (Nat.le_add_right t u))))
      (k.trans (Nat.mul_le_mul_left _ (V.reserve_mono G (Nat.le_add_left u t))))
  | wrap x d j _ ih =>
    obtain ⟨a,p,f⟩ := ih
    exact ⟨a,.wrap x d j p,f.trans (Nat.mul_le_mul (Nat.le_add_left _ _)
      (V.reserve_mono G (Nat.le_add_left _ _)))⟩

end Verifier
end
end OwfCommit.PrintedCircuit.Static
