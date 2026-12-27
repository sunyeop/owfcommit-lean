import OwfCommit.Circuits.Frontier.Entry
import OwfCommit.Simulation.VerifierInput.Walk

/-!
# Entire CSLib Frontier circuits and measured outputs

Both execution functions use chronological order. Matrix equality is
proved before measurement and before discarding any wire. The theorem
also follows Frontier's filter convention on invalid codes. On valid
lists each code contributes exactly one gate in both directions.
-/
namespace OwfCommit.FrontierCircuit

open Cslib.Quantum (GateCode PlacedGate Circuit)
open FiniteGateSet (basis stepOf Local)
open VerifierInputWalk (Steps)
open SimulatorCost (run step)
open Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000
set_option maxRecDepth 2700

def gates (q : ℕ) (cs : List GateCode) : List (Local q) := cs.filterMap (lower q)

def word (q : ℕ) (cs : List GateCode) : Steps q :=
  (gates q cs).map fun g => stepOf g false

variable {q : ℕ}

theorem placement {g : Local q} {c : GateCode} {p : PlacedGate q}
    (hg : lower q c = some g) (hp : GateCode.toPlacedGate? q c = some p) :
    p.matrix.val = (step (stepOf g false)).submatrix (basis q) (basis q) := by
  ext y x : 1
  exact entry g c hg hp y x

theorem matrix (q : ℕ) (cs : List GateCode) :
    (Circuit.matrix (Circuit.ofCodes q cs)).val =
      (run (word q cs)).submatrix (basis q) (basis q) := by
  induction cs with
  | nil =>
    simp [word,gates,run,submatrix_one_equiv]
  | cons c cs ih =>
    have eq := same_parser q c
    cases h : lower q c with
    | none =>
      have bad : GateCode.toPlacedGate? q c = none := by
        cases e : GateCode.toPlacedGate? q c <;> simp_all
      simpa only [Circuit.ofCodes,word,gates,List.filterMap_cons,h,bad] using ih
    | some g =>
      obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp (show (GateCode.toPlacedGate? q c).isSome from
        by rw [← eq,h]; rfl)
      have a : Circuit.ofCodes q (c::cs) = p :: Circuit.ofCodes q cs := by
        simp [Circuit.ofCodes,hp]
      have b : word q (c::cs) = stepOf g false :: word q cs := by
        simp [word,gates,h]
      rw [a,b,Circuit.matrix_cons,Submonoid.coe_mul,ih,placement h hp,
        submatrix_mul_equiv,run]

theorem measured (q : ℕ) (cs : List GateCode) (x y : Bits q) :
    Circuit.measure (Circuit.ofCodes q cs) x y =
      ENNReal.ofReal (‖run (word q cs) (basis q y) (basis q x)‖ ^ 2) := by
  rw [Circuit.measure_apply,Circuit.run,Circuit.eval,Cslib.Quantum.unitaryEquiv_apply]
  simp [mulVec,dotProduct,matrix]

def Valid (q : ℕ) (cs : List GateCode) := ∀ c ∈ cs, GateCode.WellFormed q c

theorem size (q : ℕ) (cs : List GateCode) :
    (word q cs).length ≤ cs.length := by
  rw [word,List.length_map]
  exact List.length_filterMap_le ..

theorem full_size (cs : List GateCode) (h : Valid q cs) :
    (word q cs).length = cs.length := by
  rw [word,List.length_map]
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨g,e⟩ := Option.isSome_iff_exists.mp ((accepted c).mpr (h c (by simp)))
    have eq := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    simp only [gates,List.filterMap_cons,e,List.length_cons] at *
    exact congrArg Nat.succ eq

theorem release (cs : List GateCode) (h : Valid q cs) :
    (gates q cs).map raise = cs.map some := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨g,e⟩ := Option.isSome_iff_exists.mp ((accepted c).mpr (h c (by simp)))
    have t : gates q (c::cs) = g :: gates q cs := by simp [gates,e]
    rw [t,List.map_cons,List.map_cons,(lower_iff c g).mp e]
    exact congrArg _ (ih (fun d hd => h d (List.mem_cons_of_mem _ hd)))

theorem realize (l : List (Local q)) (h : ∀ g ∈ l, ∀ i, g ≠ .t i) :
    ∃ cs, Valid q cs ∧ gates q cs = l := by
  induction l with
  | nil => exact ⟨[],by simp [Valid],rfl⟩
  | cons g l ih =>
    obtain ⟨c,e⟩ := Option.isSome_iff_exists.mp ((common g).mpr (h g (by simp)))
    obtain ⟨cs,v,rfl⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    refine ⟨c :: cs,?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | h
      · exact covers _ _ e
      · exact v a h
    · simp [gates,(lower_iff c g).mpr e]

end
end OwfCommit.FrontierCircuit
