import V19ResponderProofTrial
import V19TargetProofArithmetic
import V19IndexedWireHash

/-! Finite metered controllers for the selector, public input, and the two measured strings. -/
namespace OwfCommit.V19ResponderProofWidth

open Filter NativeTargetHash
open V19PublicKey (Index)
open V19FairTapeMachine (Code append WidthCode)
open V19UniformInverter (backend)
open V19LengthProofRead (observe)
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open V19ResponderProofLaw V19ResponderProofTrial
open V19FairTapeMachine (WidthProgram)
open V19TargetProofArithmetic
open V19RoutineProofGrowth (const self)

variable {F : Family} {I : Index F} (C : V19IndexedWireHash.Code I)

def copiesCode : WidthCode F.copies :=
  let d := sub C.inputWidth C.outputWidth
  { program := .ceilDiv .input d.program
    result := by
      intro n
      simp [WidthProgram.execute,Family.copies,ShiftedTargetHash.compressionCopies]
    polynomial := ((clock unary).add (clock d)).add
      ((((const id 3).mul ((self id).add (const id 1))).mul
        (((self id).add (bound d)).add (const id 1))).mono
          fun n => WidthProgram.ceiling_cost n (d.program.execute n).1) }

def choiceCode : WidthCode (choice F) := logTwo (copiesCode C)

def inputCode : WidthCode (input I) := add C.indexWidth C.inputWidth

def suppliedCode : WidthCode (supplied I) := add (inputCode C) (choiceCode C)

def widthCode : WidthCode F.width := mul (copiesCode C) C.inputWidth

def pairCode : WidthCode (pairWidth F) := add (widthCode C) (widthCode C)

end
end OwfCommit.V19ResponderProofWidth

