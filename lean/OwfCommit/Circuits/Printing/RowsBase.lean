import OwfCommit.Circuits.Ancillas.NativeMatrix
import OwfCommit.Circuits.Ancillas.SenderPorts

/-!
# Equality under an injection of measured work rows

A matched row represents the same Kraus operator on the surviving
private register. Every extra row of the larger measurement is zero.
This criterion is independent of any classical report or test.
-/
namespace OwfCommit.PrintedCircuit.Static.Rows

open Matrix ClassicalInteraction ProverInstruments
open FreshAncilla (Simple action results bits)
open CircuitFreshSender (initial discard binary)
open FiniteGateSet (basis)
open CircuitContinuation (Report)
open NativeSenderOpening (readEffect)
open CompiledViews (withReference)
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000
set_option maxRecDepth 2700

structure Match {q : ℕ} (S T : Simple q) (e : Fin (2^S.work) ↪ Fin (2^T.work)) : Prop where
  on : ∀ i, T.column (e i) = S.column i
  off : ∀ j, j ∉ Set.range e → T.column j = 0

variable {q r : ℕ} (A : Simple q)

theorem bits_row (i : Fin (2^A.work)) :
    bits (results A.work 0 (A.outcome i)).1 (results A.work 0 (A.outcome i)).2 =
      (basis A.work).symm i := by
  simp only [Simple.outcome,Equiv.coe_fn_mk,Equiv.apply_symm_apply]
  funext j
  exact Fin.append_left _ _ j

theorem report_row (t : Bits A.work → Report) (i : Fin (2^A.work)) :
    (action A.body A.valid t).report (A.outcome i) = t ((basis A.work).symm i) :=
  congrArg t (bits_row A i)

theorem discard_row (i : Fin (2^A.work)) :
    (discard A.body A.valid).kraus (A.outcome i) = A.column i :=
  A.kraus i 0

theorem binary_row (t : Bits A.work → Bool) (b : Bool) (i : Fin (2^A.work)) :
    (binary A.body A.valid t).kraus b (A.outcome i) =
      if t ((basis A.work).symm i) = b then A.column i else 0 := by
  change (if t (bits (results A.work 0 (A.outcome i)).1
    (results A.work 0 (A.outcome i)).2) = b then
    (discard A.body A.valid).kraus (A.outcome i) else 0) = _
  rw [bits_row,discard_row]

namespace Match

variable {S T : Simple q} {e : Fin (2^S.work) ↪ Fin (2^T.work)} (H : Match S T e)

include H

/-- Only the matched rows of the second sum contribute. -/
theorem sum_rows {M : Type} [AddCommMonoid M]
    (f : Fin (2^S.work) → Operator (2^q) → M)
    (g : Fin (2^T.work) → Operator (2^q) → M)
    (same : ∀ i K, f i K = g (e i) K) (zero : ∀ j, g j 0 = 0) :
    (∑ i, f i (S.column i)) = ∑ j, g j (T.column j) := by
  refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
  · intro j miss
    rw [H.off j miss,zero]
  · intro i
    rw [same,H.on]

theorem sum_kraus {M : Type} [AddCommMonoid M] (F : Operator (2^q) → M) (z : F 0 = 0) :
    (∑ i, F ((discard S.body S.valid).kraus i)) =
      ∑ j, F ((discard T.body T.valid).kraus j) := by
  refine (S.outcome.sum_comp (fun i => F ((discard S.body S.valid).kraus i))).symm.trans ?_
  refine Eq.trans ?_ (T.outcome.sum_comp (fun j => F ((discard T.body T.valid).kraus j)))
  simp only [discard_row]
  exact H.sum_rows (fun _ => F) (fun _ => F) (fun _ _ => rfl) (fun _ => z)

theorem discard_eq (ρ : Operator (2^q)) :
    (discard S.body S.valid).apply ρ = (discard T.body T.valid).apply ρ :=
  H.sum_kraus (fun K => K * ρ * Kᴴ) (by simp)

theorem pullback_eq (X : Operator (2^q)) :
    (discard S.body S.valid).pullback X = (discard T.body T.valid).pullback X :=
  H.sum_kraus (fun K => Kᴴ * X * K) (by simp)

theorem initial_eq : initial S.body S.valid = initial T.body T.valid := by
  have ext (a b : State (2^q)) (same : a.density = b.density) : a = b := by
    cases a
    cases b
    cases same
    rfl
  apply ext
  exact H.discard_eq (SharedOpening.blankState 0).density

theorem discard_joint (r : ℕ) (ρ : Operator (2^q*r)) :
    (withReference (discard S.body S.valid) r).apply ρ =
      (withReference (discard T.body T.valid) r).apply ρ :=
  H.sum_kraus (fun K => CircuitDefer.evolve r K ρ)
    (by simp [CircuitDefer.evolve,RewindCircuit.extend])

variable (t : Bits S.work → Bool) (u : Bits T.work → Bool)
    (agree : ∀ i, t ((basis _).symm i) = u ((basis _).symm (e i))) (b : Bool)

include agree

theorem sum_binary {M : Type} [AddCommMonoid M] (F : Operator (2^q) → M) (z : F 0 = 0) :
    (∑ i, F ((binary S.body S.valid t).kraus b i)) =
      ∑ j, F ((binary T.body T.valid u).kraus b j) := by
  refine (S.outcome.sum_comp (fun i => F ((binary S.body S.valid t).kraus b i))).symm.trans ?_
  refine Eq.trans ?_ (T.outcome.sum_comp (fun j => F ((binary T.body T.valid u).kraus b j)))
  simp only [binary_row]
  exact H.sum_rows (fun i K => F (if t ((basis _).symm i) = b then K else 0))
    (fun j K => F (if u ((basis _).symm j) = b then K else 0))
    (fun i _ => by rw [agree i]) (fun _ => by simp [z])

theorem binary_eq :
    readEffect (binary S.body S.valid t) b = readEffect (binary T.body T.valid u) b :=
  H.sum_binary t u agree b (fun K => Kᴴ * K) (by simp)

theorem binary_joint (ρ : JointOperator (2^q) r) :
    (binary S.body S.valid t).branch b ρ = (binary T.body T.valid u).branch b ρ :=
  H.sum_binary t u agree b
    (fun K => extendReference _ r K * ρ * (extendReference _ r K)ᴴ) (by simp)

end Match
end
end OwfCommit.PrintedCircuit.Static.Rows
