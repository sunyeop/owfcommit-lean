import OwfCommit.Circuits.Transcript.AllocationMachine
import OwfCommit.Circuits.Transcript.ClockSlots
import OwfCommit.Circuits.Transcript.QueryShift

/-!
# Charging the actual allocator to the source simulator

Given the public parameter, the number of vertices returned by the
reduction, the statement length and the private qubit count, the same
finite machine writes the three fields of the simulator allocation.
Exactness holds for every positive dimension. Cost bounds also hold
at dimension zero, as required by the source clock.
-/
namespace OwfCommit.TranscriptCircuit

open ArgumentReduction
open CircuitSimulator (Algorithm)
open WordAlgorithmGrowth (Poly self const)
open WordAlgorithmPair (pack)
open StackProgramCompose (Outputs)
open UniformTuringMachine (Runs)
open TranscriptBuffer (Processor encode)
open SourceSimulator (inputSize)

open private OwfCommit.TranscriptCircuit.log_shift from OwfCommit.Circuits.Transcript.QueryShift
open private OwfCommit.TranscriptCircuit.measure OwfCommit.TranscriptCircuit.onInput_iff
  OwfCommit.TranscriptCircuit.original_input from OwfCommit.Circuits.Transcript.Clock

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 2600

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)

def allocationReport (c k n : ℕ) (x : Message) (d : ℕ) : Message :=
  pack (capacity c k (originalSize D n x d)) (pack (extent D c k n x d)
    (pack (Nat.clog 2 ((d * StatementRegister.width x) * 2^(extent D c k n x d))) []))

theorem allocationSize_pos (n : ℕ) (x : Message) {d : ℕ} (pos : 0 < d) :
    allocationSize n (D.target n x).vertices x.length (Nat.clog 2 d) =
      originalSize D n x d := by
  rw [originalSize,SimulatorCost.size,StatementRegister.width_eq_pow]
  exact congrArg (fun q => n + (D.target n x).vertices + q + 1)
    (OwfCommit.TranscriptCircuit.log_shift (2*x.length+1) 0 pos (by decide)).symm

theorem allocationSize_eq (n : ℕ) (x : Message) (p : ℕ) :
    allocationSize n (D.target n x).vertices x.length p = originalSize D n x (2^p) := by
  simpa only [Nat.clog_pow _ _ Nat.one_lt_two] using
    allocationSize_pos D n x (d := 2^p) (by positivity)

theorem allocationBank_eq (c k n : ℕ) (x : Message) (p : ℕ) :
    bankWidth c k n (allocationSize n (D.target n x).vertices x.length p) =
      extent D c k n x (2^p) :=
  congrArg (bankWidth c k n) (allocationSize_eq D n x p)

theorem allocationQubits_pos (c k n : ℕ) (x : Message) {d : ℕ} (pos : 0 < d) :
    allocationQubits c k n (D.target n x).vertices x.length (Nat.clog 2 d) =
      Nat.clog 2 ((d * StatementRegister.width x) * 2^(extent D c k n x d)) := by
  have width : 0 < d * StatementRegister.width x := by
    rw [StatementRegister.width_eq_pow]
    positivity
  have E : Nat.clog 2 ((d * StatementRegister.width x) * 2^(extent D c k n x d)) =
      Nat.clog 2 (d * StatementRegister.width x) + extent D c k n x d :=
    OwfCommit.TranscriptCircuit.log_shift _ 0 width (by decide)
  rw [E,allocationQubits,allocationSize_pos D n x pos,StatementRegister.width_eq_pow]
  exact congrArg (fun q => q + extent D c k n x d)
    (OwfCommit.TranscriptCircuit.log_shift (2*x.length+1) 0 pos (by decide)).symm

theorem allocationQubits_eq (c k n : ℕ) (x : Message) (p : ℕ) :
    allocationQubits c k n (D.target n x).vertices x.length p =
      Nat.clog 2 ((2^p * StatementRegister.width x) * 2^(extent D c k n x (2^p))) := by
  simpa only [Nat.clog_pow _ _ Nat.one_lt_two] using
    allocationQubits_pos D c k n x (d := 2^p) (by positivity)

theorem allocationOutput_pos (c k n : ℕ) (x : Message) {d : ℕ} (pos : 0 < d) :
    allocationOutput c k n (D.target n x).vertices x.length (Nat.clog 2 d) =
      allocationReport D c k n x d := by
  rw [allocationOutput,allocationSize_pos D n x pos,allocationQubits_pos D c k n x pos]
  rfl

theorem allocationOutput_eq (c k n : ℕ) (x : Message) (p : ℕ) :
    allocationOutput c k n (D.target n x).vertices x.length p =
      allocationReport D c k n x (2^p) := by
  simpa only [Nat.clog_pow _ _ Nat.one_lt_two] using
    allocationOutput_pos D c k n x (d := 2^p) (by positivity)

namespace Allocation

variable {c k : ℕ} (A : Allocation c k)

theorem source_writes (n : ℕ) (x : Message) (p : ℕ) :
    let u := allocationInput n (D.target n x).vertices x.length p
    Outputs A.writer u.length u (allocationReport D c k n x (2^p)) := by
  rw [← allocationOutput_eq D c k n x p]
  exact A.writes _ _ _ _

theorem source_writes_pos (n : ℕ) (x : Message) {d : ℕ} (pos : 0 < d) :
    let u := allocationInput n (D.target n x).vertices x.length (Nat.clog 2 d)
    Outputs A.writer u.length u (allocationReport D c k n x d) := by
  rw [← allocationOutput_pos D c k n x pos]
  exact A.writes _ _ _ _

def sourceCharge (n : ℕ) (x : Message) (d : ℕ) :=
  A.charge n (D.target n x).vertices x.length (Nat.clog 2 d)

theorem source_tm0_pos (n : ℕ) (x : Message) {d : ℕ} (pos : 0 < d) :
    Runs (UniformTuringMachine.Back.machine A.writer.program)
      (allocationInput n (D.target n x).vertices x.length (Nat.clog 2 d))
      (allocationReport D c k n x d) (sourceCharge D A n x d) := by
  rw [← allocationOutput_pos D c k n x pos]
  apply (A.tm0_run _ _ _ _).more
  simp only [sourceCharge,charge]
  omega

theorem source_tm0 (n : ℕ) (x : Message) (p : ℕ) :
    Runs (UniformTuringMachine.Back.machine A.writer.program)
      (allocationInput n (D.target n x).vertices x.length p)
      (allocationReport D c k n x (2^p)) (sourceCharge D A n x (2^p)) := by
  simpa only [Nat.clog_pow _ _ Nat.one_lt_two] using
    source_tm0_pos D A n x (d := 2^p) (by positivity)

theorem source_count (n : ℕ) (x : Message) {d : ℕ} (pos : 0 < d) :
    let t := (allocationInput n (D.target n x).vertices x.length (Nat.clog 2 d)).length
    sourceCharge D A n x d =
      t + A.writer.fuel t + A.tm0Clock t + (allocationReport D c k n x d).length := by
  rw [← allocationOutput_pos D c k n x pos]
  rfl

theorem source_bound :
    ∃ a b : ℕ, ∀ n x d, sourceCharge D A n x d ≤ a*(inputSize n x d)^b := by
  apply (OwfCommit.TranscriptCircuit.onInput_iff _).mp
  refine A.charge_poly (X := ℕ × Message × ℕ) (r := OwfCommit.TranscriptCircuit.measure)
    (n := Prod.fst) (h := fun i => (D.target i.1 i.2.1).vertices)
    (l := fun i => i.2.1.length) (p := fun i => Nat.clog 2 i.2.2) ?_
  have L := (self OwfCommit.TranscriptCircuit.measure).add
    (OwfCommit.TranscriptCircuit.original_input D)
  apply (L.add (const OwfCommit.TranscriptCircuit.measure 4)).mono
  intro i
  simp only [allocationInput_length,OwfCommit.TranscriptCircuit.measure,
    originalSize,SimulatorCost.size]
  omega

/-- The TM0 transition table is fixed before the source input is chosen. -/
theorem source_table :
    ∃ a b : ℕ, ∀ n x d, 0 < d →
      Runs (UniformTuringMachine.Back.machine A.writer.program)
        (allocationInput n (D.target n x).vertices x.length (Nat.clog 2 d))
        (allocationReport D c k n x d) (a*(inputSize n x d)^b) := by
  obtain ⟨a,b,h⟩ := source_bound D A
  exact ⟨a,b,fun n x d pos => (source_tm0_pos D A n x pos).more (h n x d)⟩

include A in
theorem source_nand :
    ∃ f : Message → Message, CircuitBoolean.Direct f ∧ ∀ n x d, 0 < d →
      f (allocationInput n (D.target n x).vertices x.length (Nat.clog 2 d)) =
        allocationReport D c k n x d :=
  ⟨CircuitHonest.run A.writer,A.direct,fun n x _ pos =>
    (A.run_output _ _ _ _).trans (allocationOutput_pos D c k n x pos)⟩

def clock (G : Algorithm) (n : ℕ) (x : Message) (d : ℕ) :=
  enlargedClock D c k G n x d + sourceCharge D A n x d

theorem polynomial {V : Type} (F : V → Algorithm) :
    SourceSimulator.Polynomial F (clock D A) := by
  intro v
  have H := (OwfCommit.TranscriptCircuit.onInput_iff _).mpr (enlarged_algorithm D c k F v)
  have C := (OwfCommit.TranscriptCircuit.onInput_iff _).mpr (source_bound D A)
  exact (OwfCommit.TranscriptCircuit.onInput_iff _).mp (H.add C)

def postClock (extra : ℕ → ℕ → ℕ) (G : Algorithm) (n : ℕ) (x : Message) (d : ℕ) :=
  extraClock D c k extra G n x d + sourceCharge D A n x d

theorem post_polynomial (extra : ℕ → ℕ → ℕ) {V : Type} (F : V → Algorithm)
    (E : ∃ a b : ℕ, ∀ n B, extra n B ≤ a*(n+B+1)^b) :
    SourceSimulator.Polynomial F (postClock D A extra) := by
  intro v
  have H := (OwfCommit.TranscriptCircuit.onInput_iff _).mpr (extra_algorithm D c k extra F E v)
  have C := (OwfCommit.TranscriptCircuit.onInput_iff _).mpr (source_bound D A)
  exact (OwfCommit.TranscriptCircuit.onInput_iff _).mp (H.add C)

variable {H : Processor} (B : SlotsDecoder H)

theorem slots_polynomial {V : Type} (F : V → Algorithm) :
    SourceSimulator.Polynomial F (postClock D A B.charge) :=
  post_polynomial D A B.charge F B.charge_bound

/-- The same bound covers every readout and pays for the concrete allocator,
including the compiled TM0 clock and the three unary fields it writes. -/
theorem execution_bound (G : Algorithm) :
    ∃ a b : ℕ, ∀ n x d,
      let m := capacity c k (originalSize D n x d)
      let t := slotsWidth n m
      ∀ y : Fin (2^((n+1)^2*(m+2))),
        enlargedClock D c k G n x d +
          ((slotsInput n m y).length + B.writer.fuel t + (B.layout t).wireCount +
            ((B.layout t).capacity+1) + (encode (B.read n m y)).length) +
          sourceCharge D A n x d ≤ a*(inputSize n x d)^b := by
  obtain ⟨a,b,h⟩ := slots_polynomial D A B (fun _ : Unit => G) ()
  refine ⟨a,b,fun n x d y => ?_⟩
  exact (Nat.add_le_add_right (Nat.add_le_add_left
    (B.count n (capacity c k (originalSize D n x d)) y) _) _).trans (h n x d)

theorem programs {V S : Type} {processor : S → Processor}
    (F : V → S) (alg : S → Algorithm) (a b : S → ℕ)
    (allocator : ∀ s, Allocation (a s) (b s)) (decoder : ∀ s, SlotsDecoder (processor s)) :
    SourceSimulator.Polynomial F
      (fun s => postClock D (allocator s) (decoder s).charge (alg s)) :=
  fun v => slots_polynomial D (allocator (F v)) (decoder (F v)) (alg ∘ F) v

end Allocation
end
end OwfCommit.TranscriptCircuit
