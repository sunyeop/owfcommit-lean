import OwfCommit.Circuits.Ancillas.Native
import OwfCommit.Circuits.Ancillas.SenderPorts

/-!
# Exact sender operations for an unguarded native packet

The only history at width zero contributes no bit to the observer.
Reindexing the outcomes by the measured work value preserves each
Kraus operator, including all zero-probability branches.
-/
namespace OwfCommit.PrintedCircuit.Static.Packet

open Matrix ClassicalInteraction ProverInstruments
open CircuitContinuation (Report)
open FreshAncilla (Simple action bits results slice)
open CircuitFreshSender (discard initial binary)
open CircuitModel (Port Interface physical machine)
open SharedOpeningProgram (Hardware)
open GateStreamPaddingOpening (load adaptive_eq)
open FiniteGateSet (basis)
open NativeSenderOpening (readEffect)
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 2700

variable {q : ℕ} (S : Simple q)

theorem discard_kraus (u : Fin (2^S.work)) :
    (physical S.rawWord).discard.kraus u =
      (discard S.body S.valid).kraus (S.outcome u) :=
  (S.raw_kraus u).trans (S.kraus u 0).symm

theorem outcome_bits (u : Fin (2^S.work)) :
    bits (results S.work 0 (S.outcome u)).1 (results S.work 0 (S.outcome u)).2 =
      (basis S.work).symm u := by
  simp only [Simple.outcome,Equiv.coe_fn_mk,Equiv.apply_symm_apply]
  funext i
  exact Fin.append_left _ _ i

private theorem reindex {M : Type} [AddCommMonoid M]
    (f : Fin (2^S.work) → M) (g : Fin S.run.outcomes → M)
    (e : ∀ i, f i = g (S.outcome i)) :
    (∑ i, f i) = ∑ i, g i := by
  rw [← S.outcome.sum_comp g]
  exact Finset.sum_congr rfl fun i _ => e i

private theorem discard_sum {M : Type} [AddCommMonoid M] (f : Operator (2^q) → M) :
    (∑ i, f ((physical S.rawWord).discard.kraus i)) =
    (∑ i, f ((discard S.body S.valid).kraus i)) :=
  reindex S (fun i => f ((physical S.rawWord).discard.kraus i))
    (fun i => f ((discard S.body S.valid).kraus i)) (fun i => congrArg f (discard_kraus S i))

theorem discard_eq (ρ : Operator (2^q)) :
    (physical S.rawWord).discard.apply ρ = (discard S.body S.valid).apply ρ :=
  discard_sum S (fun K => K * ρ * Kᴴ)

theorem discard_joint (r : ℕ) (ρ : Operator (2^q*r)) :
    (CompiledViews.withReference (physical S.rawWord).discard r).apply ρ =
      (CompiledViews.withReference (discard S.body S.valid) r).apply ρ :=
  discard_sum S (fun K => CircuitDefer.evolve r K ρ)

private theorem state_ext {d : ℕ} {a b : State d} (e : a.density = b.density) : a = b := by
  cases a
  cases b
  cases e
  rfl

theorem initial_eq : (physical S.rawWord).initial = initial S.body S.valid := by
  apply state_ext
  rw [AdaptiveSender.initial_density,discard_eq S]
  rfl

section Reports

variable (L : Fin (2^S.work) → Report) (t : Bits S.work → Report)
  (e : ∀ i, L i = t ((basis _).symm i)) (ρ : State (2^q))

theorem outcome_branch (i : Fin (2^S.work)) :
    ((physical S.rawWord).measure L).branch ρ i =
      (action S.body S.valid t).branch ρ (S.outcome i) := by
  simp only [Action.branch,Port.measure,MeasuredGateError.action,action,
    Finset.univ_unique,Finset.sum_singleton]
  exact congrArg (fun K : Operator (2^q) => K * ρ.density * Kᴴ) (discard_kraus S i)

theorem outcome_posterior (i : Fin (2^S.work)) :
    ((physical S.rawWord).measure L).posterior ρ i =
      (action S.body S.valid t).posterior ρ (S.outcome i) := by
  apply state_ext
  simp only [Action.posterior,Action.weight,outcome_branch S L t ρ i]

include e in
theorem measure_eq :
    ((physical S.rawWord).measure L).run ρ = (action S.body S.valid t).run ρ := by
  ext z
  rw [Action.run,Action.run,PMF.map_apply,PMF.map_apply,tsum_fintype,tsum_fintype]
  apply reindex S
  intro i
  have read : ((physical S.rawWord).measure L).report i =
      (action S.body S.valid t).report (S.outcome i) :=
    (e i).trans (congrArg t (outcome_bits S i).symm)
  simp only [read,outcome_posterior S L t ρ i,Action.outcomeLaw,PMF.ofFintype_apply,
    Action.weight,outcome_branch S L t ρ i]

end Reports

section Tests

variable (L : Fin (2^S.work) → Bool) (t : Bits S.work → Bool)
  (e : ∀ i, L i = t ((basis _).symm i))
include e

theorem test_kraus (b : Bool) (i : Fin (2^S.work)) :
    ((physical S.rawWord).test L).kraus b i =
      (binary S.body S.valid t).kraus b (S.outcome i) := by
  change (if L i = b then (physical S.rawWord).discard.kraus i else 0) =
    (if t (bits (results S.work 0 (S.outcome i)).1 (results S.work 0 (S.outcome i)).2) = b
      then (discard S.body S.valid).kraus (S.outcome i) else 0)
  rw [e,outcome_bits,discard_kraus]

private theorem test_sum {M : Type} [AddCommMonoid M] (b : Bool)
    (f : Operator (2^q) → M) :
    (∑ i, f (((physical S.rawWord).test L).kraus b i)) =
      ∑ i, f ((binary S.body S.valid t).kraus b i) :=
  reindex S (fun i => f (((physical S.rawWord).test L).kraus b i))
    (fun i => f ((binary S.body S.valid t).kraus b i))
      (fun i => congrArg f (test_kraus S L t e b i))

theorem test_eq :
    readEffect ((physical S.rawWord).test L) true =
      readEffect (binary S.body S.valid t) true :=
  test_sum S L t e true (fun K => Kᴴ * K)

theorem test_joint (b : Bool) {r : ℕ} (ρ : JointOperator (2^q) r) :
    ((physical S.rawWord).test L).branch b ρ =
      (binary S.body S.valid t).branch b ρ :=
  test_sum S L t e b (fun K => extendReference _ r K * ρ * (extendReference _ r K)ᴴ)

end Tests

theorem select_eq (M : Hardware) (n q : ℕ) (w : Message) :
    ((machine M).select n (2^q) w).1 = physical (Simple.snapshot M n q w).rawWord := by
  cases h : load M n (2^q) w with
  | some L =>
    let R := fun u => (machine M).read n (w ++ u)
    simp only [Interface.select,machine,adaptive_eq,h,Option.map_some,
      Simple.snapshot,Simple.loaded_word L R]
    rfl
  | none =>
    have nil {a b : ℕ} (e : a = b) :
        (e ▸ ([] : List (SimulatorCost.Step FiniteGateSet.gates a)) :
          List (SimulatorCost.Step FiniteGateSet.gates b)) = [] := by
      subst b
      rfl
    rw [Simple.snapshot,h]
    simp only [Interface.select,machine,adaptive_eq,h,Option.map_none]
    change Port.idle (2^q) = physical (Simple.stopped q).rawWord
    simp only [Simple.rawWord,Simple.stopped,nil]
    rfl

end
end OwfCommit.PrintedCircuit.Static.Packet
