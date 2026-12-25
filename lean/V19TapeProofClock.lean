import V19TapeProofWidth
import V19TapeProofRun
import V19UniformInverter

/-! A polynomial clock covers all physical inputs, including tapes
with the marker in the wrong position. The simulation claim is needed
only on the one marked extension of each logical tape. -/
namespace OwfCommit.V19TapeProofClock

open V19FairTapeMachine V19PooledInverterSynthesis V19PaddedFairTape
open private OwfCommit.V19HonestTapeCost.Poly.add OwfCommit.V19HonestTapeCost.Poly.mul
  OwfCommit.V19HonestTapeCost.Poly.constant OwfCommit.V19HonestTapeCost.Poly.mono
  OwfCommit.V19HonestTapeCost.Poly.pow from V19HonestTapeCost
open V19UniformInverter V19TapeProofWidth V19UniformWordMachine
open V19TapeProofRun (marked)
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
      marked (inputWord n (append y t)) (V19TapeProofWidth.length C n-w n-1) := by
  rw [inputWord,inputWord,append_cells,append_cells,extend_word]
  simp only [marked,List.append_assoc]

def budget (n : ℕ) : ℕ :=
  Q.machine.fuel n + 4*(n+1+(d n + V19TapeProofWidth.length C n)) + 3

include hd in
theorem budget_poly : Polynomial (budget C Q) := by
  let add := @OwfCommit.V19HonestTapeCost.Poly.add
  let mul := @OwfCommit.V19HonestTapeCost.Poly.mul
  let constant := OwfCommit.V19HonestTapeCost.Poly.constant
  have size : Polynomial (fun n => n+1) := ⟨1,1,by simp⟩
  have cost : Polynomial Q.machine.fuel := ⟨_,_,fun _ => le_rfl⟩
  exact add (add cost (mul (constant 4) (add size (add hd (length_poly C))))) (constant 3)

def timing : Cover (budget C Q) :=
  Classical.choice (cover_iff.mpr (budget_poly C hd Q))

def compiled : QuantumCode (fun n => d n + V19TapeProofWidth.length C n) where
  machine := ⟨V19TapeProofProgram.wrap Q.machine.program,(timing C hd Q).c,(timing C hd Q).k⟩
  layout := Q.layout
  mode := Q.mode
  inputPolynomial := OwfCommit.V19HonestTapeCost.Poly.add hd (length_poly C)

theorem simulates (n : ℕ) (y : Bits (d n)) (t : Bits (w n))
    {b : V19GateStream.Block} (h : Q.parsed n (append y t) = some b) :
    (compiled C hd Q).parsed n (append y (extend t (room C n))) = some b := by
  obtain ⟨out,halt,decoded⟩ := Option.bind_eq_some_iff.mp h
  have fit := (timing C hd Q).fits n
  unfold budget at fit
  rw [← inputWord_length n (append y (extend t (room C n))),extend_input] at fit
  obtain ⟨new,done,word⟩ := V19TapeProofRun.run Q.machine.program
    (inputWord n (append y t)) _ halt fit
  rw [QuantumCode.parsed,extend_input]
  change ((V19TapeProofProgram.wrap Q.machine.program).run (timing C hd Q |>.size n) _).bind _ = _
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

end OwfCommit.V19TapeProofClock
