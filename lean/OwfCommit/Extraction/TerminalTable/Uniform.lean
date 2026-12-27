import OwfCommit.Extraction.TerminalTable.Budget
import OwfCommit.Extraction.TerminalTable.History
import OwfCommit.Recording.ResponseSampler.Data

/-! Uniform commands and final reports for six sequential measurements.
All script data is obtained through the same classical input, and the
reflection choice is computed from the fourth observed slot. -/
namespace OwfCommit.TerminalTable
open SenderMemoryScript
open StackProgramCode StackProgramUnary WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin
open ResponseSamplerData (Access Slots Serves)
open ProverInitializationTape (Tape)
open RoundSchedulePlan (bytes)
open VerifierInputLoad (instructions gatesOf)
open VerifierInputList (Commands)
open MeasuredProgramSpec (record)
open GateStream (encodeStep)
open WordAlgorithmSequence (serial)
noncomputable section
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r p v : X → ℕ} {u : X → Word} {S : ∀ x, Script (p x) (v x)}
    {Y : Type} {s : Y → ℕ} {z : Y → Word} {a : Y → X} {k : Y → ℕ}
    {h : ∀ i, List (Bits (k i))}

theorem commands (input : Fits r u) (B : Built r u S) (A : Access r u s z a) (H : Tape s z h) :
    Commands s z (fun i => gatesOf ((run (S (a i)) (k i)).word (h i))) := by
  have O := number A.fit 1
  have T := H.rest A.fit O
  have U := T.rest A.fit O
  have V := U.rest A.fit O
  have W := V.rest A.fit O
  have b := flag_code A.fit V (A.get B.sector.env)
  have F := reflect_code (R := fun i => (S (a i)).reflect) A.fit b
    (fun c => A.get (B.reflect c).commands)
  have G := A.get (copy_static input B.width).commands
  have J := choose_code A.fit W F G
  have K := choose_code A.fit V (A.get B.sector.commands) J
  have L := choose_code A.fit U (A.get B.accepted.commands) K
  have M := choose_code A.fit T (A.get B.phase.commands) L
  apply (choose_code A.fit H (A.get B.prepare.commands) M).output
  exact fun i => congrArg (serial encodeStep) (word_eq _ _).symm

theorem report (R : Computes r u (digits r)) (B : Built r u S)
    (A : Access r u s z a) (H : Tape s z h) :
    Computes s z (fun i => record ((run (S (a i)) (k i)).output (h i))) := by
  have O := number A.fit 1
  have U := (H.rest A.fit O).rest A.fit O
  have V := U.rest A.fit O
  have W := (V.rest A.fit O).rest A.fit O
  have f := flag_code A.fit U (A.get B.accepted.env)
  have g := flag_code A.fit V (A.get B.sector.env)
  have l := read_code A.fit W (A.get B.width)
  exact B.report a _ _ _ A.fit (A.get R) A.read f g l

theorem uniform (input : Fits r u) (R : Computes r u (digits r)) (B : Built r u S)
    (a : Y → X) (k : Y → ℕ) (h : ∀ i, List (Bits (k i)))
    (fit : Fits s z) (scale : Poly s (fun i => r (a i))) (read : Computes s z (fun i => u (a i)))
    (K : Computes s z (digits k)) (H : Computes s z (fun i => bytes (h i)))
    (L : Computes s z (digits fun i => (h i).length)) (_limit : ∀ i, (h i).length ≤ 6) :
    Commands s z (fun i => gatesOf ((run (S (a i)) (k i)).word (h i))) ∧
    Computes s z (fun i => record ((run (S (a i)) (k i)).output (h i))) := by
  have A : Access r u s z a := ⟨fit,scale,read⟩
  have T : Tape s z h := ⟨K,L,H⟩
  exact ⟨commands input B A T,report R B A T⟩

theorem serves {k : X → ℕ} (input : Fits r u) (R : Computes r u (digits r)) (B : Built r u S)
    (K : Computes r u (digits k)) :
    Serves r u (fun x => run (S x) (k x)) (fun _ => 6) (fun _ => record) where
  command _ h A H _ := commands input B A (h := h) ⟨A.get K,H.count,H.data⟩
  output _ h A H _ := report R B A (h := h) ⟨A.get K,H.count,H.data⟩

end
end OwfCommit.TerminalTable
