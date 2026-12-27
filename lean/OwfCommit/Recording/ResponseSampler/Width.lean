import OwfCommit.Recording.ResponseSampler.Trial
import OwfCommit.Hashing.TargetReduction.Arithmetic
import OwfCommit.Hashing.IndexedWireHash

/-! Finite metered controllers for the selector, public input, and the two measured strings. -/
namespace OwfCommit.ResponseSamplerWidth

open Filter NativeTargetHash
open PublicHashKey (Index)
open FairTapeMachine (Code append WidthCode)
open UniformInverter (backend)
open LengthPreservingHashRead (observe)
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open ResponseSamplerLaw ResponseSamplerTrial
open FairTapeMachine (WidthProgram)
open TargetReductionArithmetic
open WordAlgorithmGrowth (const self)

variable {F : Family} {I : Index F} (C : IndexedWireHash.Code I)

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
end OwfCommit.ResponseSamplerWidth
