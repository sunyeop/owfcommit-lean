import OwfCommit.Hashing.TargetReduction.Tape
import OwfCommit.Circuits.OutputMap.Map

/-! Compile the one-query reduction, including all three exact fair draws, the changed classical input, and a candidate extracted from the observed output. -/
namespace OwfCommit.TargetReductionDraw

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift index source extended)
open GateArithmeticPacket (cat)
open LengthPreservingHashEndpoint (Instance)
open HonestImplementationBits (dot width)
open TargetReductionLinear (MatrixKey linear affine)
open TargetReductionProduct (Blocks Keys digest)
open TwoPhaseCommitment (splitTape)
open TargetReductionMatrix
open TargetReductionPacket (block guesses depth publicKey keyWidth family input Choice selector cases)
open TargetReductionWidths
open WordAlgorithmWidth (invoke)
open NormalizationInput (Transform Uniform pieces split_append)
open FairTapeMachine (append WidthCode)
open TargetReductionTransport (Function2 Routine)
open PermutationDecoder (binary)
open TargetReductionTape
open TargetReductionTransport (before after)
open HonestImplementationWidth (polynomial)
open FairTapeMachine (Code)
open UniformInverter (backend)
open LengthPreservingHashRead (observe)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable (L : Instance)

theorem pre_code : Uniform (pre L) := by
  intro X r n u w h N W
  let p := fun x => parts L (n x) (w x)
  let z := fun x => (p x).2.1
  let c := fun x => coord L (n x) (z x)
  obtain ⟨Y,A,Z,K⟩ := parse L (w := w) h N W
  have R := pick_code L (z := z) h N Z
  obtain ⟨J,I,T,P⟩ := TargetReductionRoute.decode L (q := fun x => pick L (n x) (z x)) h N R
  have E := (TargetReductionRoute.route L (c := c) h N K A Y J I T P).2
  exact (cat h E A).output (fun _ => (FairTapeMachine.append_cells ..).symm)

theorem post_code : Routine (post L) := by
  intro X r n u b h N B
  let t := fun x => splitTape (tape L (n x)) (data L (n x)) (b x)
  let w := fun x => (t x).1
  let p := fun x => parts L (n x) (w x)
  let z := fun x => (p x).2.1
  let c := fun x => coord L (n x) (z x)
  obtain ⟨W,U⟩ := pieces (v := b) (a := fun x => tape L (n x)) h
    (invoke (inputCode L.program) h N) B
  obtain ⟨Y,A,Z,K⟩ := parse L (w := w) h N W
  have R := pick_code L (z := z) h N Z
  obtain ⟨J,I,T,P⟩ := TargetReductionRoute.decode L (q := fun x => pick L (n x) (z x)) h N R
  have E := (TargetReductionRoute.route L (c := c) h N K A Y J I T P).2
  exact (TargetReductionRoute.route L (c := c) h N E U Y J I T P).1

theorem transport (P : Code backend (query L)) :
    ∃ Q : Code backend (tape L), ∀ n w, observe Q n (L.v n) w =
      (observe P n (data L n) (pre L n w)).map (Option.map (post L n w)) := by
  obtain ⟨R,eq⟩ := before (polynomial (tapeCode L)) (pre_code L) P
  obtain ⟨Q,correct⟩ := after (@SamplerOutputMap.map) R (tapeCode L) (inputCode L.program)
    L.program (post L) (post_code L)
  refine ⟨Q,fun n w => ?_⟩
  rw [correct,eq]

def run (P : Code backend (query L)) (n : ℕ) (y : Bits (L.v n)) :
    PMF (Option (Bits (L.v n))) :=
  (PMF.uniformOfFintype (Bits (data L n))).bind fun x =>
    (PMF.uniformOfFintype (Bits (coins L n))).bind fun z =>
      (PMF.uniformOfFintype (Bits (keys L n))).bind fun k =>
        let i := coord L n z
        let q := (family (L.g n) n).edit i y k x
        (observe P n (data L n) (append q x)).map
          (Option.map ((family (L.g n) n).read i q))

theorem program (P : Code backend (query L)) :
    ∃ R : Code backend L.v, ∀ n y, observe R n (L.v n) y = run L P n y := by
  obtain ⟨Q,eq⟩ := transport L P
  have D := inputCode L.program
  have S := choiceCode L.program
  have K := keyCode L.program
  let firstStep : Code backend (second L) :=
    .fair (polynomial (secondCode L)) (polynomial K) K Q
  let next : Code backend (first L) :=
    .fair (polynomial (firstCode L)) (polynomial S) S firstStep
  refine ⟨.fair L.small (polynomial D) D next,fun n y => ?_⟩
  unfold run
  rw [observe]
  apply congrArg (PMF.bind _)
  funext x
  unfold next
  rw [observe]
  apply congrArg (PMF.bind _)
  funext z
  unfold firstStep
  rw [observe]
  apply congrArg (PMF.bind _)
  funext k
  rw [eq]
  change (observe P n _ (pre L n (make L n y x z k))).map
    (Option.map (post L n (make L n y x z k))) = _
  unfold pre post
  simp only [TargetReductionTape.made,altered]

end
end OwfCommit.TargetReductionDraw
