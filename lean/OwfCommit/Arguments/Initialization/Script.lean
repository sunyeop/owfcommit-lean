import OwfCommit.Simulation.BranchWeights.Tree
import OwfCommit.Opening.OpeningCoinExecution

/-! A finite sequence of measured calls. Each word depends only on the preceding
fine labels. A missing word is an idle slot with a zero label. -/
namespace OwfCommit.ProverInitializationScript

open ClassicalInteraction ProverInstruments FiniteGateSet
open RoundSchedulePlan (Plan pad pad_read bytes)
open HeavyParentInstrument (Program)
open PreKeyInstrument (measured)
open SharedOpening (Word)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 2300
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {d k : ℕ} {X Y Z : Type}

abbrev History (k : ℕ) := List (Bits k)

def probe (W : Word d d) :=
  (W.record (C := Unit) (fun _ => none)).instrument

def label (k : ℕ) {e : ℕ} (i : Fin (2^e)) := pad k ((basis e).symm i)

def readout (e : ℕ) (xs : History k) : Fin (2^e) :=
  basis e (pad e (xs.headD (fun _ => false)))

theorem readout_label {e k : ℕ} (h : e ≤ k) (i : Fin (2^e)) : readout e [label k i] = i := by
  simp only [readout,label,List.headD_cons,pad_read h,Equiv.apply_symm_apply]

structure Script (d k : ℕ) (X : Type) where
  word : History k → Option (Word d d)
  value : History k → X

namespace Script

def plan (A : Script d k X) : Plan d k := ⟨A.word,fun _ => false⟩

def runAt (A : Script d k X) : ℕ → History k → State d → PMF (X × State d)
  | 0,h,ρ => PMF.pure (A.value h,ρ)
  | n+1,h,ρ =>
    match A.word h with
    | none => runAt A n (h ++ [fun _ : Fin k => false]) ρ
    | some W => (measured (probe W) ρ).bind fun p =>
        runAt A n (h ++ [label k p.1]) p.2

abbrev run (A : Script d k X) (n : ℕ) := A.runAt n []

def pure (x : X) : Script d k X := ⟨fun _ => none,fun _ => x⟩

def call (k : ℕ) (W : Word d d) (f : Fin (2^W.env) → X) : Script d k X :=
  ⟨fun _ => some W,fun h => f (readout W.env h)⟩

def map (A : Script d k X) (f : X → Y) : Script d k Y :=
  ⟨A.word,f ∘ A.value⟩

def bind (A : Script d k X) (m : ℕ) (B : X → Script d k Y) : Script d k Y where
  word h := if h.length < m then A.word h else (B (A.value (h.take m))).word (h.drop m)
  value h := (B (A.value (h.take m))).value (h.drop m)

def limit (A : Script d k X) (m : ℕ) : Script d k X where
  word h := if h.length < m then A.word h else none
  value h := A.value (h.take m)

def Valid (A : Script d k X) : Prop :=
  ∀ (h : History k) (W : Word d d), A.word h = some W →
    (∀ i, W.blank i = finProdFinEquiv (i,0)) ∧ W.env ≤ k ∧ W.gates.length ≤ k

@[simp] theorem pure_run (x : X) (n : ℕ) (ρ : State d) :
    (pure (k := k) x).run n ρ = PMF.pure (x,ρ) := by
  suffices ∀ h : History k, (pure (k := k) x).runAt n h ρ = PMF.pure (x,ρ) from this []
  induction n with
  | zero => intro h; rfl
  | succ n ih => intro h; rw [runAt]; exact ih _

theorem call_run (W : Word d d) (f : Fin (2^W.env) → X) (fit : W.env ≤ k) (ρ : State d) :
    (call k W f).run 1 ρ = (measured (probe W) ρ).map fun p => (f p.1,p.2) := by
  rw [run,runAt]
  simp only [runAt,call,List.nil_append,readout_label fit]
  rfl

theorem map_run (A : Script d k X) (f : X → Y) (n : ℕ) (ρ : State d) :
    (A.map f).run n ρ = (A.run n ρ).map fun p => (f p.1,p.2) := by
  suffices ∀ h, (A.map f).runAt n h ρ = (A.runAt n h ρ).map fun p => (f p.1,p.2) from this []
  induction n generalizing ρ with
  | zero => intro h; rw [runAt,runAt,PMF.pure_map]; rfl
  | succ n ih =>
    intro h
    rw [runAt,runAt]
    rw [show (A.map f).word h = A.word h from rfl]
    cases A.word h with
    | none => exact ih _ _
    | some W =>
      rw [PMF.map_bind]
      exact congrArg (PMF.bind _) (funext fun p => ih _ _)

private theorem after (A : Script d k X) (m : ℕ) (B : X → Script d k Y)
    (n : ℕ) (h r : History k) (eq : h.length = m) (ρ : State d) :
    (A.bind m B).runAt n (h ++ r) ρ = (B (A.value h)).runAt n r ρ := by
  subst m
  induction n generalizing r ρ with
  | zero => simp [runAt,bind]
  | succ n ih =>
    rw [runAt,runAt]
    have e : (A.bind h.length B).word (h ++ r) = (B (A.value h)).word r := by
      simp [bind]
    rw [e]
    cases (B (A.value h)).word r with
    | none => rw [List.append_assoc]; exact ih _ _
    | some W =>
      apply congrArg (PMF.bind _)
      funext p
      rw [List.append_assoc]
      exact ih _ _

theorem bind_run (A : Script d k X) (m : ℕ) (B : X → Script d k Y) (n : ℕ) (ρ : State d) :
    (A.bind m B).run (m+n) ρ = (A.run m ρ).bind fun p => (B p.1).run n p.2 := by
  suffices ∀ (r : ℕ) (h : History k), h.length+r=m →
      (A.bind m B).runAt (r+n) h ρ = (A.runAt r h ρ).bind fun p => (B p.1).run n p.2 from
    this m [] (by simp)
  intro r
  induction r generalizing ρ with
  | zero =>
    intro h len
    rw [Nat.zero_add,runAt,PMF.pure_bind]
    simpa only [List.append_nil] using after A m B n h [] len ρ
  | succ r ih =>
    intro h len
    have lt : h.length < m := by omega
    have Len (x : Bits k) : (h ++ [x]).length+r=m := by simp; omega
    have e : (A.bind m B).word h = A.word h := ite_eq_left lt
    rw [Nat.succ_add,runAt,runAt,e]
    cases A.word h with
    | none => exact ih _ _ (Len _)
    | some W =>
      rw [PMF.bind_bind]
      exact congrArg (PMF.bind _) (funext fun p => ih _ _ (Len _))

theorem limit_run (A : Script d k X) {m n : ℕ} (eq : m ≤ n) (ρ : State d) :
    (A.limit m).run n ρ = A.run m ρ := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le eq
  have e : A.limit m = A.bind m pure := by
    rfl
  rw [e,bind_run]
  simp

theorem valid_pure (x : X) : Valid (d := d) (k := k) (pure x) := by
  intro h W eq
  contradiction

theorem valid_call (W : Word d d) (f : Fin (2^W.env) → X)
    (blank : ∀ i, W.blank i = finProdFinEquiv (i,0)) (fit : W.env ≤ k) (len : W.gates.length ≤ k) :
    Valid (call k W f) := by
  intro h V eq
  have e : W = V := Option.some.inj eq
  subst V
  exact ⟨blank,fit,len⟩

theorem Valid.map {A : Script d k X} (ok : A.Valid) (f : X → Y) : (A.map f).Valid := ok

theorem Valid.bind {A : Script d k X} (ok : A.Valid) (m : ℕ) {B : X → Script d k Y}
    (next : ∀ x, (B x).Valid) : (A.bind m B).Valid := by
  intro h W e
  simp only [Script.bind] at e
  split at e
  · exact ok _ _ e
  · exact next _ _ _ e

theorem Valid.limit {A : Script d k X} (ok : A.Valid) (m : ℕ) : (A.limit m).Valid :=
  ok.bind m valid_pure

end Script
end
end OwfCommit.ProverInitializationScript
