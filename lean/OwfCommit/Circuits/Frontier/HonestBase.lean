import OwfCommit.Circuits.Honest.Honest
import OwfCommit.Circuits.Turing.MathlibTMEquivalence
import OwfCommit.Strings.External.Bridge

/-!
# Mathlib machines for the original honest NAND functions

One finite table computes the decoded output of a given NAND family on
every word, even outside a protocol's input format. On encoded inputs the
same table realizes the specified output with a polynomial bound in the
original parameter whenever the input length has such a bound.
-/

namespace OwfCommit.FrontierCircuit.Honest

open Turing
open CircuitBoolean (Family)
open CircuitHonest (Realizes evaluate Width)
open UniformTuringMachine (Polynomial Runs)
open WordAlgorithmCalc (Fits)
open WordAlgorithmGrowth (Poly self const)
open StackProgramUnary (ones)
open WordAlgorithmJoin (digits)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000

variable {X : Type} {r : X → ℕ} {u v : X → Message} {A : Family}

theorem polynomial (A : Family) : Polynomial List.length id (evaluate A) :=
  (UniformTuringMachine.computes_iff _).mpr (CircuitHonest.evaluate_computable A)

/-- No predicate on legal inputs is needed for the machine's behaviour
on other words. Its table is fixed before the input length is chosen. -/
theorem realizes_iff_extension :
    Realizes u v ↔ ∃ f : Message → Message, Polynomial List.length id f ∧
      ∀ x, f (u x) = v x := by
  constructor
  · rintro ⟨B,h⟩
    exact ⟨evaluate B,polynomial B,h⟩
  · rintro ⟨f,h,e⟩
    exact CircuitHonest.realizes_iff.mpr
      ((((UniformTuringMachine.computes_iff f).mp h).restrict u).output e)

/-- A table required to halt only on the format can also be replaced
by a single total extension using the usual packet-length clock. -/
theorem realizes_iff_tm :
    Realizes u v ↔ Polynomial (fun x => (u x).length) u v := by
  constructor
  · rintro ⟨B,h⟩
    obtain ⟨Λ,I,M,F,c,k,t⟩ := polynomial B
    refine ⟨Λ,I,M,F,c,k,fun x => ?_⟩
    rw [← h x]
    exact t (u x)
  · intro h
    obtain ⟨M,H⟩ := h.machine (self _)
    obtain ⟨B,b⟩ := CircuitHonest.realize_machine M
    exact ⟨B,fun x => (b _).trans (CircuitHonest.run_eq M (H x) le_rfl)⟩

/-- Plain unary input and output, with no delimiter given to TM0. -/
def Public (m : ℕ → ℕ) := Polynomial id ones (digits m)

theorem public_iff (m : ℕ → ℕ) : Public m ↔ Width m := by
  have h : Poly (id : ℕ → ℕ) (fun n => (ones n).length) :=
    WordAlgorithmJoin.fit.mpr (self id)
  rw [Public,UniformTuringMachine.machine_iff h,CircuitHonest.width_iff,
    LengthBridge.generated_iff_outputs]
  rfl

theorem Public.polynomial {m : ℕ → ℕ} (h : Public m) : Poly id m :=
  ((public_iff m).mp h).polynomial

/-- Keep the table itself in the certificate, so that its runs on all
lengths and the time bound on protocol inputs refer to a single machine. -/
structure Engine (A : Family) where
  states : Type
  start : Inhabited states
  finite : Finite states
  table : TM0.Machine (Option Bool) states
  coefficient : ℕ
  degree : ℕ
  total : ∀ w : Message, @Runs states start table w (evaluate A w)
    (coefficient*(w.length+1)^degree)

namespace Engine

theorem exists_for (A : Family) : Nonempty (Engine A) := by
  obtain ⟨Λ,I,M,F,c,k,t⟩ := polynomial A
  exact ⟨⟨Λ,I,F,M,c,k,t⟩⟩

variable (M : Engine A)

def clock (l : ℕ) := M.coefficient*(l+1)^M.degree

theorem clock_poly : Poly id M.clock := ⟨M.coefficient,M.degree,fun _ => le_rfl⟩

include M in
theorem uniform : Polynomial List.length id (evaluate A) :=
  ⟨M.states,M.start,M.table,M.finite,M.coefficient,M.degree,M.total⟩

theorem runs {w y : Message} (e : evaluate A w = y) :
    @Runs M.states M.start M.table w y (M.clock w.length) := by
  rw [← e]
  exact M.total w

include M in
theorem timed (fit : Fits r u) (h : ∀ x, evaluate A (u x) = v x) :
    Polynomial r u v := by
  let _ : Inhabited M.states := M.start
  obtain ⟨c,k,time⟩ := M.clock_poly.compose (a := fun x => (u x).length) fit
  exact ⟨M.states,M.start,M.table,M.finite,c,k,fun x => (M.runs (h x)).more (time x)⟩

end Engine

/-- Exact input, output and external size for one honest operation. -/
structure Execution {X : Type} (r : X → ℕ) (u v : X → Message) where
  nand : Family
  machine : Engine nand
  fits : Fits r u
  correct : ∀ x, evaluate nand (u x) = v x

namespace Execution

variable (E : Execution r u v)

theorem by_table (x : X) :
    @Runs E.machine.states E.machine.start E.machine.table (u x) (v x)
      (E.machine.clock (u x).length) := E.machine.runs (E.correct x)

theorem time : Poly r (fun x => E.machine.clock (u x).length) :=
  E.machine.clock_poly.compose (a := fun x => (u x).length) E.fits

theorem wires : Poly r (fun x => E.nand.wireCount (u x).length) :=
  E.nand.polynomial.compose (a := fun x => (u x).length) E.fits

include E in
theorem timed : Polynomial r u v := E.machine.timed E.fits E.correct

include E in
theorem output : Fits r v := E.timed.length E.fits

include E in
theorem realizes : Realizes u v := ⟨E.nand,E.correct⟩

theorem of_realizes (fit : Fits r u) (h : Realizes u v) : Nonempty (Execution r u v) := by
  obtain ⟨A,a⟩ := h
  obtain ⟨M⟩ := Engine.exists_for A
  exact ⟨⟨A,M,fit,a⟩⟩

theorem packet (h : Realizes u v) :
    Nonempty (Execution (fun x => (u x).length) u v) :=
  of_realizes (self _) h

end Execution

end
end OwfCommit.FrontierCircuit.Honest
