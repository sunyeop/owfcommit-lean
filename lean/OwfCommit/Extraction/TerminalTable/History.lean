import OwfCommit.Extraction.SenderMemory.Script
import OwfCommit.Arguments.Initialization.Tape

/-! The controller reads the two measured markers and the terminal
register even on a truncated history. Missing slots are filled as
prescribed by the output rule of an elementary measured action. -/
namespace OwfCommit.TerminalTable
open SenderMemoryScript
open StackProgramCode StackProgramUnary WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin WordAlgorithmRelease WordAlgorithmBit
open WordAlgorithmPredicate (iteWord natLt)
open ProverInitializationTape (Tape padded)
open RoundSchedulePlan (pad)
open FiniteGateSet (RawStep)
open VerifierInputLoad (instructions gatesOf)
open VerifierInputList (Commands)
open GateStream (encodeStep)
open WordAlgorithmSequence (serial)
open GateArithmeticPacket (cat)
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def grab {k : ℕ} (e : ℕ) (h : List (Bits k)) := pad e (h.headD (fun _ => false))

def flag {k : ℕ} (e : ℕ) (h : List (Bits k)) := SenderMemoryScript.first (grab e (h.take 1))

def advance {k : ℕ} (h : List (Bits k)) := h.drop 1

def choose {k p : ℕ} (h : List (Bits k)) (W : Row p) (tail : List RawStep) :=
  if h.length < 1 then instructions W else tail

theorem word_eq {p v k : ℕ} (S : Script p v) (h : List (Bits k)) :
    gatesOf ((run S k).word h) =
      choose h S.prepare (choose (advance h) S.phase (choose (advance (advance h)) S.accepted
        (choose (advance (advance (advance h))) S.sector
          (choose (advance (advance (advance (advance h))))
            (S.reflect (flag S.sector.env (advance (advance (advance h))))) (instructions (copy p)))))) := by
  simp only [run,ResponseSamplerLocal.bind,MeasuredProgramLocal.action,choose,advance,flag,grab,
    apply_ite gatesOf]
  rfl

theorem output_eq {p v k : ℕ} (S : Script p v) (h : List (Bits k)) :
    (run S k).output h = S.report
      (flag S.accepted.env (advance (advance h))) (flag S.sector.env (advance (advance (advance h))))
      (grab p (advance (advance (advance (advance (advance h)))))) := rfl

variable {X : Type} {r k e p : X → ℕ} {u : X → Word} {h : ∀ x, List (Bits (k x))}
    {W : ∀ x, Row (p x)} {tail : X → List RawStep}

theorem read_code (input : Fits r u) (H : Tape r u h) (E : Computes r u (digits e)) :
    Computes r u (fun x => List.ofFn (grab (e x) (h x))) := by
  apply (H.read input E).output
  intro x
  simp only [grab,ProverInitializationScript.readout,Equiv.symm_apply_apply]

theorem flag_code (input : Fits r u) (H : Tape r u h) (E : Computes r u (digits e)) :
    Computes r u (fun x => [flag (e x) (h x)]) := by
  have C := read_code input (H.first input (number input 1)) E
  apply (WordAlgorithmSlice.take input (cat input C (literal input [false])) (number input 1)).output
  intro x
  exact (padded 1 (grab (e x) ((h x).take 1))).trans (by simp [List.ofFn_succ,flag,SenderMemoryScript.first])

theorem choose_code (input : Fits r u) (H : Tape r u h)
    (A : Commands r u (fun x => instructions (W x))) (B : Commands r u tail) :
    Commands r u (fun x => choose (h x) (W x) (tail x)) := by
  apply (iteWord input (natLt input H.length (number input 1)) A B).output
  intro x
  simp only [choose,apply_ite (serial encodeStep)]

theorem reflect_code {R : ∀ x, Bool → Row (p x)} {b : X → Bool}
    (input : Fits r u) (B : Computes r u (fun x => [b x]))
    (A : ∀ c, Commands r u (fun x => instructions (R x c))) :
    Commands r u (fun x => instructions (R x (b x))) := by
  apply (byBit input B (A true) (A false)).output
  intro x
  dsimp only
  cases b x <;> rfl

end
end OwfCommit.TerminalTable
