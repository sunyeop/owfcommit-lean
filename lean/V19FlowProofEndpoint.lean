import V19FlowProofMachine
import V19FlowProofLayout
import V19FlowProofParse
import V19ReadoutProofBlock

/-! Compile adaptive measured programs to one uniform family of ordinary gate blocks with exact output probabilities. -/
namespace OwfCommit.V19FlowProofEndpoint

open V19StackProofCode (Word)
open V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofMul
open V19RoutineProofFlush (fits_of_computes)
open V19RoutineProofPair (pack pair pack_len)
open V19RoutineProofScan (project prefixLen wrap)
open V19RoutineProofPredicate (natLt iteWord)
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine)
open V19DecodeProofLoad (gatesOf)
open V19ScheduleProofPlan (bytes bytes_length)
open V19CoherentProofShape (Setup bank reads outputs input input_length clock clock_length zeroes)
open V19CoherentProofStage (Bounded ComputesPlan)
open V19FlowProofSpec (Family Specification Uniform record)
open V19FlowProofBorn (scheduled)
open scoped Classical
open V19FlowProofInput (Config setup headerCode)
open V19FlowProofRead (skip tossed trail chunks_len)
open V19FlowProofLayout (space)
open V19PathProofLayout (W realization)
open V19WireProofLayoutSizes (Sizes)
open V19DecodeProofList (Commands)
open V19GateStream (rawStep)
open V19FiniteGateSet (basis)
open V19FlowProofSpec (Compiled average)
open V19FlowProofParse (coins records)
open V19HonestProofBits (len)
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
  simp only [device,V19FlowProofLayout.commands]
  exact V19PathProofLayoutCode.commands (setup A) M S.input S.memory S.width S.count
    S.random (headerCode A S.input S.scale)

include S in
theorem uniform : V19ReadoutProofBlock.Uniform A.size A.arg (read A P M) := by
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
    exact V19FlowProofLayout.fits (b i) M (width A (j i))
  let draws := fun i => tossed (b i) (w i)
  let h := fun i => trail (b i) (w i)
  have eq : ∀ i, (h i).length = A.t (j i) := fun i => chunks_len ..
  have K : Computes s z (digits fun i => (h i).length) :=
    B.t.output (fun i => congrArg ones (eq i).symm)
  exact (S.uniform j draws h F R U (coins B w D long) (records B w D long) K
    (fun i => (eq i).le)).2

include S in
theorem compileWith : Compiled A.size A.arg A.t P := by
  obtain ⟨M,ok⟩ := V19FlowProofMachine.uniform (A := A) P S
  obtain ⟨L,code,proof⟩ := V19ReadoutProofBlock.generate (fun x => (device A M x).forward)
    (read A P M) S.input S.scale (digitsOf A P S M) S.output (emitted A P S M) (uniform A P S M)
  refine ⟨L,code,fun x => ?_⟩
  obtain ⟨a,b,fit,result⟩ := proof x
  refine ⟨a,b,fit,fun y => ?_⟩
  rw [result]
  have bounded := V19FlowProofMachine.bounded (A := A) P S x
  let R := realization (setup A x) M (width A x) rfl (scheduled (P x)) bounded (ok x)
  apply V19FlowProofBorn.observe (P x) R
  intro b h len i
  have tr := V19FlowProofLayout.trace (setup A x) M (width A x) rfl
    (scheduled (P x)) bounded (ok x) b h len i
  let w := V19CoherentProofScatter.desc
    (V19PathProofSpec.finish (device A M x) (R.labels b h) i)
  change (P x (tossed (setup A x) w)).output (trail (setup A x) w) = _
  change tossed (setup A x) w = b ∧ trail (setup A x) w = h at tr
  rw [tr.1,tr.2]

theorem compile {r : X → ℕ} {u : X → Word} {t p k c v : X → ℕ} {P : Family p k c v}
    (S : Specification r u t P) : Compiled r u t P :=
  compileWith ⟨r,u,p,k,t,c⟩ P S

end

end OwfCommit.V19FlowProofEndpoint
