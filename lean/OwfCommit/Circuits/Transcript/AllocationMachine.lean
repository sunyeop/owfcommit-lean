import OwfCommit.Circuits.Transcript.Recover
import OwfCommit.Circuits.Turing.MathlibTMEquivalence
import OwfCommit.Circuits.Honest.HonestRuns

/-!
# Computing the transcript allocation on a finite machine

All inputs are unary. The last field is the original private qubit count.
The output contains the message capacity, the transcript bank width and
the qubit count of the combined private, statement and bank registers.
The allocator never writes the exponential Hilbert-space dimension.
-/
namespace OwfCommit.TranscriptCircuit

open WordAlgorithmCalc (Computes Fits)
open WordAlgorithmJoin (digits plus number)
open WordAlgorithmMul (times)
open WordAlgorithmPair (pack pair head tail pack_len)
open WordAlgorithmGrowth (Poly self const)
open WordAlgorithmFlush (fits_of_computes)
open UniformWordMachine (Machine)
open StackProgramCompose (Outputs)
open UniformTuringMachine (Polynomial Runs)
open CircuitHonest (run run_computable run_eq)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
set_option maxRecDepth 2400

def allocationSize (n h l p : ℕ) := n + h + (p + (2*l + 1)) + 1

def allocationQubits (c k n h l p : ℕ) :=
  p + (2*l + 1) + bankWidth c k n (allocationSize n h l p)

def allocationInput (n h l p : ℕ) : Message := pack n (pack h (pack l (pack p [])))

def allocationOutput (c k n h l p : ℕ) : Message :=
  pack (capacity c k (allocationSize n h l p))
    (pack (bankWidth c k n (allocationSize n h l p)) (pack (allocationQubits c k n h l p) []))

theorem allocationInput_length (n h l p : ℕ) :
    (allocationInput n h l p).length = n+h+l+p+4 := by
  simp only [allocationInput,pack_len,List.length_nil]
  omega

theorem allocationOutput_length (c k n h l p : ℕ) :
    (allocationOutput c k n h l p).length =
      capacity c k (allocationSize n h l p) + bankWidth c k n (allocationSize n h l p) +
        allocationQubits c k n h l p + 3 := by
  simp only [allocationOutput,pack_len,List.length_nil]
  omega

theorem allocation_fields (c k : ℕ) {X : Type} {r n h l p : X → ℕ} {u : X → Message}
    (F : Fits r u) (N : Computes r u (digits n)) (H : Computes r u (digits h))
    (L : Computes r u (digits l)) (P : Computes r u (digits p)) :
    Computes r u (fun i => allocationOutput c k (n i) (h i) (l i) (p i)) := by
  have space := plus F P (plus F (times F (number F 2) L) (number F 1))
  have S := plus F (plus F (plus F N H) space) (number F 1)
  have C := capacity_computes c k F S
  have B := bankWidth_computes c k F N S
  exact WordAlgorithmPair.mk F C (WordAlgorithmPair.mk F B
    (WordAlgorithmPair.mk F (plus F space B) (WordAlgorithmRelease.literal F [])))

theorem allocation_computes (c k : ℕ) {X : Type} (n h l p : X → ℕ) :
    Computes (fun i => (allocationInput (n i) (h i) (l i) (p i)).length)
      (fun i => allocationInput (n i) (h i) (l i) (p i))
      (fun i => allocationOutput c k (n i) (h i) (l i) (p i)) := by
  let u₃ := pair p (fun _ => [])
  let u₂ := pair l u₃
  let u₁ := pair h u₂
  let u := pair n u₁
  let r := fun i => (u i).length
  have F : Fits r (pair n u₁) := self r
  have T := tail F
  have F₁ : Fits r (pair h u₂) := fits_of_computes T F
  have T₂ := T.seq (tail F₁)
  have F₂ : Fits r (pair l u₃) := fits_of_computes T₂ F
  have T₃ := T₂.seq (tail F₂)
  have F₃ : Fits r (pair p (fun _ => [])) := fits_of_computes T₃ F
  exact allocation_fields c k F (head F) (T.seq (head F₁)) (T₂.seq (head F₂))
    (T₃.seq (head F₃))

abbrev AllocationArgs := ℕ × ℕ × ℕ × ℕ

def allocationTape (i : AllocationArgs) := allocationInput i.1 i.2.1 i.2.2.1 i.2.2.2

def allocationResult (c k : ℕ) (i : AllocationArgs) :=
  allocationOutput c k i.1 i.2.1 i.2.2.1 i.2.2.2

structure Allocation (c k : ℕ) where
  writer : Machine
  writes : ∀ n h l p, Outputs writer (allocationInput n h l p).length
    (allocationInput n h l p) (allocationOutput c k n h l p)

theorem allocation_exists (c k : ℕ) : Nonempty (Allocation c k) := by
  have G : Computes (fun i => (allocationTape i).length) allocationTape (allocationResult c k) :=
    allocation_computes c k (X := AllocationArgs) (fun i => i.1) (fun i => i.2.1)
      (fun i => i.2.2.1) (fun i => i.2.2.2)
  obtain ⟨M,ok⟩ := WordAlgorithmRelease.machine G (fits_of_computes G (self _))
  exact ⟨⟨M,fun n h l p => ok (n,h,l,p)⟩⟩

namespace Allocation

variable {c k : ℕ} (A : Allocation c k)

include A in
theorem tm0 : Polynomial (fun i => (allocationTape i).length) allocationTape
    (allocationResult c k) :=
  UniformTuringMachine.of_machine A.writer (self _)
    (fun i => A.writes i.1 i.2.1 i.2.2.1 i.2.2.2)

theorem direct : CircuitBoolean.Direct (run A.writer) :=
  (CircuitBoolean.of_computes (run_computable A.writer)).direct

theorem run_output (n h l p : ℕ) :
    run A.writer (allocationInput n h l p) = allocationOutput c k n h l p :=
  run_eq A.writer (A.writes n h l p) le_rfl

theorem tm0_total : Polynomial List.length id (run A.writer) :=
  (UniformTuringMachine.nand_iff _).mpr A.direct

def tm0Clock (t : ℕ) := UniformTuringMachine.Back.clock A.writer.program t (A.writer.fuel t)

theorem tm0_run (n h l p : ℕ) :
    Runs (UniformTuringMachine.Back.machine A.writer.program) (allocationInput n h l p)
      (allocationOutput c k n h l p) (A.tm0Clock (allocationInput n h l p).length) := by
  obtain ⟨a,ran,out⟩ := A.writes n h l p
  rw [← out]
  exact UniformTuringMachine.Back.run A.writer.program (fuel := A.writer.fuel _) ran

theorem output_bound (n h l p : ℕ) :
    (allocationOutput c k n h l p).length ≤ A.writer.fuel (allocationInput n h l p).length := by
  obtain ⟨a,ran,out⟩ := A.writes n h l p
  have t := A.writer.run_bounds ran
  exact out ▸ t.1.trans t.2

/-- A common budget pays for the input, stack program, compiled TM0 simulation
and an output pass. It suffices for either implementation. -/
def charge (n h l p : ℕ) :=
  let t := (allocationInput n h l p).length
  t + A.writer.fuel t + A.tm0Clock t + (allocationOutput c k n h l p).length

theorem charge_poly {X : Type} {r n h l p : X → ℕ}
    (L : Poly r (fun i => (allocationInput (n i) (h i) (l i) (p i)).length)) :
    Poly r (fun i => A.charge (n i) (h i) (l i) (p i)) := by
  let u := fun i => allocationInput (n i) (h i) (l i) (p i)
  have T := UniformTuringMachine.clock_poly (r := fun i => (u i).length) (u := u)
    A.writer (self _)
  have O : Poly r (fun i => (allocationOutput c k (n i) (h i) (l i) (p i)).length) :=
    (L.fuel A.writer).mono fun _ => A.output_bound _ _ _ _
  exact ((L.add (L.fuel A.writer)).add (T.raise L)).add O

end Allocation
end
end OwfCommit.TranscriptCircuit
