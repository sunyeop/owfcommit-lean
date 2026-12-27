import OwfCommit.Circuits.MeasuredPrograms.Machine
import OwfCommit.Circuits.MeasuredPrograms.Layout
import OwfCommit.Circuits.MeasuredPrograms.Parse
import OwfCommit.Circuits.ReadoutCircuit.Block

/-! Compile adaptive measured programs to one uniform family of ordinary gate blocks with exact output probabilities. -/
namespace OwfCommit.MeasuredProgramEndpoint

open StackProgramCode (Word)
open StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmPair (pack pair pack_len)
open WordAlgorithmScan (project prefixLen wrap)
open WordAlgorithmPredicate (natLt iteWord)
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine)
open VerifierInputLoad (gatesOf)
open RoundSchedulePlan (bytes bytes_length)
open CoherentSimulationShape (Setup bank reads outputs input input_length clock clock_length zeroes)
open CoherentSimulationStage (Bounded ComputesPlan)
open MeasuredProgramSpec (Family Specification Uniform record)
open MeasuredProgramBorn (scheduled)
open scoped Classical
open MeasuredProgramInput (Config setup headerCode)
open MeasuredProgramRead (skip tossed trail chunks_len)
open MeasuredProgramLayout (space)
open SimulationBranchLayout (W realization)
open CircuitWiringLayoutSizes (Sizes)
open VerifierInputList (Commands)
open GateStream (rawStep)
open FiniteGateSet (basis)
open MeasuredProgramSpec (Compiled average)
open MeasuredProgramParse (coins records)
open HonestImplementationBits (len)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} (A : Config X) {v : X → ℕ} (P : Family A.p A.k A.c v)
    (S : Specification A.size A.arg A.t P) (M : Machine)

theorem width (x : X) : (setup A x).p = Nat.clog 2 (2^(A.p x)) :=
  (Nat.clog_pow _ _ Nat.one_lt_two).symm

abbrev device (x : X) := W (setup A x) M (width A x)

def read (x : X) (y : Bits (device A M x).q) : Option (Bits (v x)) :=
  (P x (tossed (setup A x) (List.ofFn y))).output (trail (setup A x) (List.ofFn y))

include S in
theorem sizes : Sizes A.size A.arg (setup A) :=
  ⟨S.input,S.memory,S.width,S.count,S.random,len S.input (headerCode A S.input S.scale)⟩

include S in
theorem digitsOf : Computes A.size A.arg (digits fun x => (device A M x).q) := by
  apply ((sizes A P S).physicalDigits M).output
  intro x
  simp only [digits,device,space]

include S in
theorem emitted : Commands A.size A.arg (fun x => (device A M x).forward.map rawStep) := by
  simp only [device,MeasuredProgramLayout.commands]
  exact SimulationBranchLayoutCode.commands (setup A) M S.input S.memory S.width S.count
    S.random (headerCode A S.input S.scale)

include S in
theorem uniform : CircuitReadoutCodeBlock.Uniform A.size A.arg (read A P M) := by
  intro Y s z j y F R U D
  let b := fun i => setup A (j i)
  let w := fun i => List.ofFn (y i)
  have scale := size F R
  have B : Sizes s z b := ⟨F,U.compose (f := j) S.memory scale,U.compose (f := j) S.width scale,
    U.compose (f := j) S.count scale,U.compose (f := j) S.random scale,
    U.compose (f := j) (sizes A P S).header scale⟩
  have long : ∀ i, skip (b i) + (b i).c + (b i).t * (b i).k ≤ (w i).length := by
    intro i
    rw [show w i = List.ofFn (y i) from rfl,List.length_ofFn]
    exact MeasuredProgramLayout.fits (b i) M (width A (j i))
  let draws := fun i => tossed (b i) (w i)
  let h := fun i => trail (b i) (w i)
  have eq : ∀ i, (h i).length = A.t (j i) := fun i => chunks_len ..
  have K : Computes s z (digits fun i => (h i).length) :=
    B.t.output (fun i => congrArg ones (eq i).symm)
  exact (S.uniform j draws h F R U (coins B w D long) (records B w D long) K
    (fun i => (eq i).le)).2

include S in
theorem compileWith : Compiled A.size A.arg A.t P := by
  obtain ⟨M,ok⟩ := MeasuredProgramMachine.uniform (A := A) P S
  obtain ⟨L,code,proof⟩ := CircuitReadoutCodeBlock.generate (fun x => (device A M x).forward)
    (read A P M) S.input S.scale (digitsOf A P S M) S.output (emitted A P S M) (uniform A P S M)
  refine ⟨L,code,fun x => ?_⟩
  obtain ⟨a,b,fit,result⟩ := proof x
  refine ⟨a,b,fit,fun y => ?_⟩
  rw [result]
  have bounded := MeasuredProgramMachine.bounded (A := A) P S x
  let R := realization (setup A x) M (width A x) rfl (scheduled (P x)) bounded (ok x)
  apply MeasuredProgramBorn.observe (P x) R
  intro b h len i
  have tr := MeasuredProgramLayout.trace (setup A x) M (width A x) rfl
    (scheduled (P x)) bounded (ok x) b h len i
  let w := CoherentSimulationScatter.desc
    (SimulationBranchSpec.finish (device A M x) (R.labels b h) i)
  change (P x (tossed (setup A x) w)).output (trail (setup A x) w) = _
  change tossed (setup A x) w = b ∧ trail (setup A x) w = h at tr
  rw [tr.1,tr.2]

theorem compile {r : X → ℕ} {u : X → Word} {t p k c v : X → ℕ} {P : Family p k c v}
    (S : Specification r u t P) : Compiled r u t P :=
  compileWith ⟨r,u,p,k,t,c⟩ P S

end

end OwfCommit.MeasuredProgramEndpoint
