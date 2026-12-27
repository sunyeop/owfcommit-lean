import OwfCommit.Arguments.Initialization.Check

/-! The same bounded transcript loop, now repeated once per earlier graph
challenge. Only the newly reported control survives a completed round. -/
namespace OwfCommit.ProverInitializationReplay

open ClassicalInteraction HamiltonianProtocol MatrixGuess ArgumentReduction
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift source extended)
open WordAlgorithmSum (numEq)
open GateArithmeticPacket (cat)
open WordAlgorithmPredicate (Checks branch natEq natLt iteWord transfer)
open WordAlgorithmScan (wrap project prefixLen)
open WordAlgorithmTrace (record)
open WordAlgorithmSequence (Data serial)
open HonestImplementationCases (Bit byTest casesOf defaultCase)
open HonestImplementationBits (len)
open ProverInitializationScript (History Script readout)
open RoundSchedulePlan (bytes bytes_length)
open VerifierInputList (Commands)
open VerifierInputLoad (instructions gatesOf)
open FiniteGateSet (basis)
open SharedOpeningProgram (Hardware Query Program adaptivePhysical guarded sourcePhysical)
open SenderMachine (memory width)
open GraphWire (frame)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open ProverInitializationRow (Public vector table packRows Edges whereAt)
open ProverInitializationTape (Tape)
open ProverInitializationPacket (packValue Present)
open ProverInitializationRepeat (Clocked Info)
open GraphAccessBasic (Traces pos edge_pos)
open VerifierInputReport (save)
attribute [local irreducible] ProtocolGrid.schedule

variable {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
  (C : Code I) (W : WidthCode d) (A : Program R)

local notation "P" => PublicTheorem.protocol I.wire f

variable {X : Type} {r k n j : X → ℕ} {u x c : X → Word} {G : X → GraphInstance}
    {e : ∀ i, Edge (G i).vertices} {t : ∀ i, Commitments (G i).vertices}
    {s : X → Transcript} {h : ∀ i, History (k i)}
    {z : ∀ i, Bits ((PublicTheorem.protocol I.wire f).receiverCoins (n i))}

open ProverInitializationRound (round answer filter stride all duration rounds)
open WordAlgorithmFind (tag Found present recover)
open ProverInitializationChannel (channel)
open ProverInitializationCapacity (budget)

section Bound

variable (B : Hardware) (a k₀ : ℕ) (y : Word) (Y : GraphInstance)

theorem final_control (j₀ : ℕ) (tc : Commitments Y.vertices × Word) (b : Bool)
    (g : History k₀) (w : Word) (eq : (answer A P a y Y k₀ j₀ b tc).value g = some w) :
    w.length ≤ ProverInitializationCapacity.budget A.toHardware a := by
  let q := Query.answer a ⟨y,Y,j₀,tc.1,tc.2,memory A.toHardware a⟩ b
  change filter P a Y b tc.1 ((channel A.toHardware a k₀ q).value g) = some w at eq
  cases hit : (channel A.toHardware a k₀ q).value g with
  | none => rw [hit] at eq; contradiction
  | some mc =>
    obtain ⟨m,c⟩ := mc
    rw [hit,filter,Option.bind_some] at eq
    dsimp only at eq
    split at eq
    · have e := Option.some.inj eq
      subst w
      exact (ProverInitializationChannel.stamp A.toHardware a k₀ q g hit).2
    · contradiction

theorem kept (j₀ : ℕ) (c₀ : Word) (g : History k₀) (w : Word)
    (eq : (ProverInitializationRound.round A P a y Y k₀ j₀ c₀).value g = some w) :
    w.length ≤ ProverInitializationCapacity.budget A.toHardware a := by
  let rem := g.drop 1
  let b := (ProverInitializationCoins.bit (width A.toHardware a) k₀).value (g.take 1)
  let l := stride P a Y.vertices
  let o := (all A P a y Y k₀ j₀ c₀).value (rem.take l)
  change (o.elim (Script.pure none) (answer A P a y Y k₀ j₀ b)).value (rem.drop l) = some w at eq
  cases ho : o with
  | none => rw [ho] at eq; contradiction
  | some tc =>
    rw [ho] at eq
    exact final_control (I := I) (f := f) A a k₀ y Y j₀ tc b _ w eq

theorem bounded (j₀ : ℕ) (c₀ : Word) (g : History k₀) :
    (tag id ((rounds A P a y Y k₀ c₀ j₀).value g)).length ≤
      c₀.length + ProverInitializationCapacity.budget A.toHardware a + 1 := by
  cases j₀ with
  | zero =>
    change (true :: c₀).length ≤ _
    simp
  | succ i =>
    let h := Script.part (duration P a Y.vertices) g i
    let o := (rounds A P a y Y k₀ c₀ i).value g
    change (tag id ((Script.step (ProverInitializationRound.round A P a y Y k₀) i o).value h)).length ≤ _
    cases o with
    | none => exact Nat.zero_le _
    | some c =>
      rw [Script.step,Option.elim_some]
      cases eq : (ProverInitializationRound.round A P a y Y k₀ i c).value h with
      | none => exact Nat.zero_le _
      | some w =>
        have le := kept (I := I) (f := f) A a k₀ y Y i c h w eq
        change (true :: w).length ≤ _
        rw [List.length_cons]
        omega

end Bound

include hf C W in
theorem visit {o : X → Option Word} (input : Fits r u) (pub : Public r u n x G j)
    (O : Found r u (fun _ => id) o) (H : Tape r u h) :
    Info r u (fun _ => tag id)
      (fun i => Script.step (ProverInitializationRound.round A P (n i) (x i) (G i) (k i)) (j i) (o i)) h := by
  apply ProverInitializationBind.casesInfo (o := o) input (present input O)
  · intro Y p c eq
    have D := input.restrict p
    have K := recover (o := fun i => o (p i)) D (O.restrict p) eq
    simp only [eq,Script.step,Option.elim_some]
    exact ProverInitializationCheck.compile hf C W A D (pub.restrict p) K (H.restrict p)
  · intro Y p eq
    simp only [eq,Script.step,Option.elim_none]
    exact ⟨literal (input.restrict p) [false],literal (input.restrict p) []⟩

include hf C W in
theorem compile (input : Fits r u) (pub : Public r u n x G j)
    (K : Computes r u c) (H : Tape r u h) :
    Info r u (fun _ => tag id)
      (fun i => rounds A P (n i) (x i) (G i) (k i) (c i) (j i)) h := by
  have L := ProverInitializationCheck.time (f := f) (G := G) C W input pub.time pub.vertices
  apply Clocked.read (m := fun i => duration P (n i) (G i).vertices) (a := j)
    (e := fun _ => tag id)
    (f := fun i => Script.step (ProverInitializationRound.round A P (n i) (x i) (G i) (k i)))
    (z := fun i => some (c i)) _ input H
  refine ⟨L,pub.repetition,cat input (literal input [true]) K,?_,?_⟩
  · have B := (size input pub.time).fuel (guarded A.observer)
    refine ⟨_,((fits_of_computes K input).add B).add (const _ 1),?_⟩
    intro i a _ w
    exact bounded (I := I) (f := f) A (n i) (k i) (x i) (G i) a (c i) w
  · intro Y p v i o w D U J _ R S
    have B := (pub.restrict p).rebase U
    exact visit hf C W A (j := i) (o := o) D
      ⟨B.time,B.statement,B.vertices,B.graph,J⟩ R S

end
end OwfCommit.ProverInitializationReplay
