import OwfCommit.Arguments.Initialization.Capacity
import OwfCommit.Arguments.Initialization.Store

/-! Polynomial capacity for every intermediate commitment table. The bound
accounts for the incoming partial table even when it contains arbitrarily
long transcripts. -/
namespace OwfCommit.ProverInitializationTable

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

open ProverInitializationCapacity (charge ceiling envelope)
open ProverInitializationEdges (one edge edges store)
open ProverInitializationRounds (rounds)

variable (n : ℕ) (x : Word) (G : GraphInstance) (k j : ℕ) (es : List (Edge G.vertices))
  (t : Commitments G.vertices) (c : Word) (h : History k)
local notation "H" => A.toHardware

def oneCost (I : Index F) (f : FunctionFamily d) (B : Hardware) (n : ℕ) :=
  2 * ceiling I d B n ((PublicTheorem.protocol I.wire f).rounds n) + 2

theorem advance (e : Edge G.vertices) (s : Commitments G.vertices) (z : Word)
    (eq : (one A P n x G k j e (t,c)).value h = some (s,z)) :
    (packRows s).length ≤ (packRows t).length + oneCost I f H n ∧
    z.length ≤ c.length + ProverInitializationCapacity.budget H n := by
  let r := (ProverInitializationCoins.fair (width H n) k ((P).receiverCoins n)).value (h.take 1)
  let y := (rounds A P n x G k j e t r ((P).rounds n) [] c).value (h.drop 1)
  change store G e t y = some (s,z) at eq
  unfold store at eq
  obtain ⟨⟨v,z'⟩,sent,res⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj res
  obtain ⟨vol,ctrl⟩ := ProverInitializationCapacity.transcript A n x G k j e t r c _ _ _ _ sent
  refine ⟨(ProverInitializationStore.increase t e v).trans ?_,ctrl⟩
  unfold oneCost
  gcongr

abbrev accumulated (a : ℕ) :=
  Script.replay (1 + (P).rounds n) (Script.step (edge A P n x G k j es)) (some (t,c)) h a

theorem size (a : ℕ) (s : Commitments G.vertices) (z : Word)
    (eq : accumulated (I := I) (f := f) A n x G k j es t c h a = some (s,z)) :
    (packRows s).length ≤ (packRows t).length + a * oneCost I f H n ∧
    z.length ≤ c.length + a * ProverInitializationCapacity.budget H n := by
  induction a generalizing s z with
  | zero =>
    change some (t,c) = some (s,z) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    simp
  | succ a ih =>
    let S := accumulated (I := I) (f := f) A n x G k j es t c h a
    let l := Script.part (1 + (P).rounds n) h a
    change (Script.step (edge A P n x G k j es) a S).value l = some (s,z) at eq
    cases prev : S with
    | none => rw [prev] at eq; contradiction
    | some sc =>
      obtain ⟨v,z₀⟩ := sc
      obtain ⟨len,ctl⟩ := ih v z₀ prev
      rw [prev] at eq
      simp only [Script.step,Option.elim_some,edge] at eq
      cases idx : es[a]? with
      | none => rw [idx] at eq; contradiction
      | some e =>
        rw [idx] at eq
        have b := advance (I := I) (f := f) A n x G k j v z₀ l e s z eq
        rw [Nat.succ_mul a,Nat.succ_mul a]
        omega

theorem encoded (a : ℕ) (le : a ≤ es.length) :
    (packValue packRows (accumulated (I := I) (f := f) A n x G k j es t c h a)).length ≤
      envelope ((packRows t).length + es.length * oneCost I f H n)
        (c.length + es.length * ProverInitializationCapacity.budget H n) := by
  cases eq : accumulated (I := I) (f := f) A n x G k j es t c h a with
  | none => exact Nat.zero_le _
  | some sc =>
    obtain ⟨v,z⟩ := sc
    obtain ⟨T,B⟩ := size (I := I) (f := f) A n x G k j es t c h a v z eq
    refine ProverInitializationCapacity.envelope_le (T.trans ?_) (B.trans ?_) <;> gcongr

end
end OwfCommit.ProverInitializationTable
