import OwfCommit.Hashing.TargetReduction.Arithmetic
import OwfCommit.Hashing.TargetReduction.Packet

/-! Finite metered programs for every public parameter, including the size of the reduction's uniform guess space. -/
namespace OwfCommit.TargetReductionWidths

open TargetReductionPacket TargetReductionEncoding TargetReductionArithmetic
open FairTapeMachine (WidthCode)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {v T : ℕ → ℕ} (W : WidthCode v)

def numberCode : WidthCode (fun n => number (v n) n) :=
  mul (mul (constCode 65536) (power (add W (constCode 1)) 4)) (add unary (constCode 1))

def blockCode : WidthCode (fun n => block (v n) n) := mul (numberCode W) W

def guessCode : WidthCode (fun n => guesses (v n) n) := mul (add W (constCode 1)) (blockCode W)

def outputCode : WidthCode (fun n => output (v n) n) := mul (guessCode W) (blockCode W)

def depthCode : WidthCode (fun n => depth (v n) n) := add (outputCode W) (constCode 1)

def inputCode : WidthCode (fun n => input (v n) n) := add (blockCode W) (depthCode W)

def capacityCode (C : WidthCode T) : WidthCode (fun n => capacity (v n) (T n)) :=
  let size := mul C W
  add (add (add (mul size size) size) (mul (sub size (constCode 1)) size)) (mul C (mul W W))

def keyCode : WidthCode (fun n => keyWidth (v n) n) :=
  mul (guessCode W) (mul (depthCode W) (capacityCode W (numberCode W)))

def caseCode : WidthCode (fun n => cases (v n) n) :=
  mul (guessCode W) (mul (depthCode W) (blockCode W))

def choiceCode : WidthCode (fun n => Nat.clog 2 (cases (v n) n)) := logTwo (caseCode W)

end
end OwfCommit.TargetReductionWidths
