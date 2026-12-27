import OwfCommit.Circuits.Inverters.Flag
import OwfCommit.Circuits.Uniform.CanonicalRepair

/-!
# A TM0 printer with an abort port and no well-formedness hypothesis

Syntax, placement, and both port checks are made on the printed bytes.
A rejected tape returns the point mass at none on every input. On a
valid tape, measure the leading flag and the following n output wires.
-/
namespace OwfCommit.FlaggedInverter.Printed

open CanonicalCircuit (Usable Admissible execute execute_iff ofBytes)
open CircuitStandard (Width)
open UniformTuringMachine (Polynomial unary_iff)
open CircuitBasis (publicFits)
open WordAlgorithmJoin (digits)
open WordAlgorithmCalc (Computes)
open WordAlgorithmPair (pack mk)
open CircuitTMReverse (Uniform)
open UniformInverter (Readout)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 690000
set_option maxRecDepth 3000

variable {d : ℕ → ℕ} {w : ℕ → Message}

def law (d : ℕ → ℕ) (w : ℕ → Message) : InverterLaw d := fun n y =>
  match execute (w n) (n+1) y with
  | none => PMF.pure none
  | some μ => μ.map read

theorem invalid {n : ℕ} (e : ¬ Usable (w n) (d n) (n+1)) (y : Bits (d n)) :
    law d w n y = PMF.pure none := by
  unfold law
  cases h : execute (w n) (n+1) y with
  | none => rfl
  | some μ => exact False.elim (e ((execute_iff _ _ y).mp (by rw [h]; rfl)))

theorem serialized (A : Flagged d) : law d A.body.serialized = A.run := by
  funext n y
  unfold law execute
  rw [A.body.readCircuit_serialized,Option.bind_some,dite_eq_left ⟨A.body.receives n,A.room n⟩]
  simp only [Flagged.run,Flagged.bits]
  apply congrArg (PMF.map read)
  apply congrArg (fun f : Bits (A.body.width n) → Bits (n+1) =>
    PMF.map f (Cslib.Quantum.Circuit.measure (A.body.circuit n)
      (Cslib.Quantum.inputState (A.body.width n) (List.ofFn y))))
  funext z i
  simp [CanonicalCircuit.field,Fin.castLE]

theorem usable (A : Flagged d) (n : ℕ) : Usable (A.body.serialized n) (d n) (n+1) :=
  ⟨_,A.body.readCircuit_serialized n,A.body.receives n,A.room n⟩

def checked (d : ℕ → ℕ) (w : ℕ → Message) :=
  Polynomial id (fun n => List.replicate n true) w ∧ ∀ n, Usable (w n) (d n) (n+1)

theorem admissible_body (h : checked d w) : Admissible d w := by
  refine ⟨h.1,fun n => ?_⟩
  obtain ⟨C,e,a,b⟩ := h.2 n
  exact ⟨C,e,a,(Nat.le_succ n).trans b⟩

def parse (d : ℕ → ℕ) (w : ℕ → Message) (h : checked d w) : Flagged d where
  body := ofBytes d w (admissible_body h)
  room n := by
    let B := ofBytes d w (admissible_body h)
    have u := h.2 n
    rw [← CanonicalCircuit.serialized_ofBytes (admissible_body h)] at u
    obtain ⟨C,e,_,b⟩ := u
    have q := Option.some.inj (e.symm.trans (B.readCircuit_serialized n))
    subst C
    exact b

theorem parsed (h : checked d w) : law d w = (parse d w h).run := by
  have e := serialized (parse d w h)
  have j : (parse d w h).body.serialized = w :=
    CanonicalCircuit.serialized_ofBytes (admissible_body h)
  rw [j] at e
  exact e

/-- For the fallback we first use a circuit with zero output data
wires. The normalization theorem then produces a physical zero flag. -/
def empty (hd : Width d) : CircuitStandard.Circuit d where
  data _ := 0
  reserve _ := 0
  ancilla _ := 0
  readout := ⟨0,1⟩
  word _ := []
  uniform := by
    have D : Computes id (digits id) (digits d) := Uniform.computes hd
    exact Uniform.of_computes (mk publicFits D
      (WordAlgorithmRelease.literal publicFits (pack 0 (pack 0 (pack 0 [false])))))

theorem empty_law (hd : Width d) : (empty hd).run = fun _ _ => PMF.pure none := by
  funext n y
  have e (j : Fin (2^0)) :
      (Readout.mk 0 1).read n 0 j = none := by simp [Readout.read,Readout.Fits]
  unfold CircuitStandard.Circuit.run
  simp only [Function.comp_def,empty,e]
  exact PMF.map_const _ _

theorem abort (hd : Width d) : ∃ A : Flagged d, A.run = fun _ _ => PMF.pure none :=
  (standard_iff hd _).mpr ⟨empty hd,empty_law hd⟩

end
end OwfCommit.FlaggedInverter.Printed
