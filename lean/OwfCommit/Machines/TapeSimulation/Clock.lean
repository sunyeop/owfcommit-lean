import OwfCommit.Machines.TapeSimulation.Width
import OwfCommit.Machines.TapeSimulation.Run
import OwfCommit.OneWayness.UniformInverter

/-! A polynomial clock covers all physical inputs, including tapes
with the marker in the wrong position. The simulation claim is needed
only on the one marked extension of each logical tape. -/
namespace OwfCommit.TapeSimulationClock

open FairTapeMachine PooledInverterSynthesis PaddedFairTape
open private OwfCommit.HonestTapeCost.Poly.add OwfCommit.HonestTapeCost.Poly.mul
  OwfCommit.HonestTapeCost.Poly.constant OwfCommit.HonestTapeCost.Poly.mono
  OwfCommit.HonestTapeCost.Poly.pow from OwfCommit.Trees.HonestTapeCost
open UniformInverter TapeSimulationWidth UniformWordMachine
open TapeSimulationRun (marked)
open scoped ENNReal Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {d w : ℕ → ℕ} (C : Cover (fun n => 2^w n)) (hd : Polynomial d)
  (Q : QuantumCode (fun n => d n + w n))

theorem marked_length {a b : ℕ} (t : Bits a) (h : a < b) :
    (marked (List.ofFn t) (b-a-1)).length = b := by
  simp only [marked,List.length_append,List.length_ofFn,List.length_cons,List.length_replicate]
  omega

def extend {a b : ℕ} (t : Bits a) (h : a < b) : Bits b := fun i =>
  (marked (List.ofFn t) (b-a-1))[i.val]'(by rw [marked_length t h]; exact i.isLt)

theorem extend_word {a b : ℕ} (t : Bits a) (h : a < b) :
    List.ofFn (extend t h) = marked (List.ofFn t) (b-a-1) :=
  (List.ofFn_congr (marked_length t h) (marked (List.ofFn t) (b-a-1)).get).symm.trans (List.ofFn_get _)

theorem extend_input (n : ℕ) (y : Bits (d n)) (t : Bits (w n)) :
    inputWord n (append y (extend t (room C n))) =
      marked (inputWord n (append y t)) (TapeSimulationWidth.length C n-w n-1) := by
  rw [inputWord,inputWord,append_cells,append_cells,extend_word]
  simp only [marked,List.append_assoc]

def budget (n : ℕ) : ℕ :=
  Q.machine.fuel n + 4*(n+1+(d n + TapeSimulationWidth.length C n)) + 3

include hd in
theorem budget_poly : Polynomial (budget C Q) := by
  let add := @OwfCommit.HonestTapeCost.Poly.add
  let mul := @OwfCommit.HonestTapeCost.Poly.mul
  let constant := OwfCommit.HonestTapeCost.Poly.constant
  have size : Polynomial (fun n => n+1) := ⟨1,1,by simp⟩
  have cost : Polynomial Q.machine.fuel := ⟨_,_,fun _ => le_rfl⟩
  exact add (add cost (mul (constant 4) (add size (add hd (length_poly C))))) (constant 3)

def timing : Cover (budget C Q) :=
  Classical.choice (cover_iff.mpr (budget_poly C hd Q))

def compiled : QuantumCode (fun n => d n + TapeSimulationWidth.length C n) where
  machine := ⟨TapeSimulationProgram.wrap Q.machine.program,(timing C hd Q).c,(timing C hd Q).k⟩
  layout := Q.layout
  mode := Q.mode
  inputPolynomial := OwfCommit.HonestTapeCost.Poly.add hd (length_poly C)

theorem simulates (n : ℕ) (y : Bits (d n)) (t : Bits (w n))
    {b : GateStream.Block} (h : Q.parsed n (append y t) = some b) :
    (compiled C hd Q).parsed n (append y (extend t (room C n))) = some b := by
  obtain ⟨out,halt,decoded⟩ := Option.bind_eq_some_iff.mp h
  have fit := (timing C hd Q).fits n
  unfold budget at fit
  rw [← inputWord_length n (append y (extend t (room C n))),extend_input] at fit
  obtain ⟨new,done,word⟩ := TapeSimulationRun.run Q.machine.program
    (inputWord n (append y t)) _ halt fit
  rw [QuantumCode.parsed,extend_input]
  change ((TapeSimulationProgram.wrap Q.machine.program).run (timing C hd Q |>.size n) _).bind _ = _
  rw [done,Option.bind_some,word]
  exact decoded

theorem on_extension (n : ℕ) (y : Bits (d n)) (t : Bits (w n)) :
    Q.execute n (append y t) = PMF.pure none ∨
      (compiled C hd Q).execute n (append y (extend t (room C n))) = Q.execute n (append y t) := by
  cases h : Q.parsed n (append y t) with
  | none => exact Or.inl (Q.execute_invalid _ _ h)
  | some b =>
    right
    rw [QuantumCode.execute,QuantumCode.execute,simulates C hd Q n y t h,h]
    rfl

end

end OwfCommit.TapeSimulationClock
