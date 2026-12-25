import V19BootProofCapacity
import V19BootProofStore

/-! Polynomial capacity for every intermediate commitment table. The bound
accounts for the incoming partial table even when it contains arbitrarily
long transcripts. -/
namespace OwfCommit.V19BootProofTable

open ClassicalInteraction HamiltonianProtocol MatrixGuess ArgumentReduction
open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofTable (room lift source extended)
open V19RoutineProofSum (numEq)
open V19CircuitProofPacket (cat)
open V19RoutineProofPredicate (Checks branch natEq natLt iteWord transfer)
open V19RoutineProofScan (wrap project prefixLen)
open V19RoutineProofTrace (record)
open V19RoutineProofSequence (Data serial)
open V19HonestProofCases (Bit byTest casesOf defaultCase)
open V19HonestProofBits (len)
open V19BootProofScript (History Script readout)
open V19ScheduleProofPlan (bytes bytes_length)
open V19DecodeProofList (Commands)
open V19DecodeProofLoad (instructions gatesOf)
open V19FiniteGateSet (basis)
open V19SharedOpeningProgram (Hardware Query Program adaptivePhysical guarded sourcePhysical)
open V19UniformSender (memory width)
open GraphWire (frame)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19BootProofRow (Public vector table packRows Edges whereAt)
open V19BootProofTape (Tape)
open V19BootProofPacket (packValue Present)
open V19BootProofRepeat (Clocked Info)
open V19GuardProofBasic (Traces pos edge_pos)
open V19DecodeProofReport (save)
attribute [local irreducible] V19Grid.schedule

variable {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
  (C : Code I) (W : WidthCode d) (A : Program R)

local notation "P" => V19PublicTheorem.protocol I.wire f

open V19BootProofCapacity (charge ceiling envelope)
open V19BootProofEdges (one edge edges store)
open V19BootProofRounds (rounds)

variable (n : ℕ) (x : Word) (G : GraphInstance) (k j : ℕ) (es : List (Edge G.vertices))
  (t : Commitments G.vertices) (c : Word) (h : History k)
local notation "H" => A.toHardware

def oneCost (I : Index F) (f : FunctionFamily d) (B : Hardware) (n : ℕ) :=
  2 * ceiling I d B n ((V19PublicTheorem.protocol I.wire f).rounds n) + 2

theorem advance (e : Edge G.vertices) (s : Commitments G.vertices) (z : Word)
    (eq : (one A P n x G k j e (t,c)).value h = some (s,z)) :
    (packRows s).length ≤ (packRows t).length + oneCost I f H n ∧
    z.length ≤ c.length + V19BootProofCapacity.budget H n := by
  let r := (V19BootProofCoins.fair (width H n) k ((P).receiverCoins n)).value (h.take 1)
  let y := (rounds A P n x G k j e t r ((P).rounds n) [] c).value (h.drop 1)
  change store G e t y = some (s,z) at eq
  unfold store at eq
  obtain ⟨⟨v,z'⟩,sent,res⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj res
  obtain ⟨vol,ctrl⟩ := V19BootProofCapacity.transcript A n x G k j e t r c _ _ _ _ sent
  refine ⟨(V19BootProofStore.increase t e v).trans ?_,ctrl⟩
  unfold oneCost
  gcongr

abbrev accumulated (a : ℕ) :=
  Script.replay (1 + (P).rounds n) (Script.step (edge A P n x G k j es)) (some (t,c)) h a

theorem size (a : ℕ) (s : Commitments G.vertices) (z : Word)
    (eq : accumulated (I := I) (f := f) A n x G k j es t c h a = some (s,z)) :
    (packRows s).length ≤ (packRows t).length + a * oneCost I f H n ∧
    z.length ≤ c.length + a * V19BootProofCapacity.budget H n := by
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
        (c.length + es.length * V19BootProofCapacity.budget H n) := by
  cases eq : accumulated (I := I) (f := f) A n x G k j es t c h a with
  | none => exact Nat.zero_le _
  | some sc =>
    obtain ⟨v,z⟩ := sc
    obtain ⟨T,B⟩ := size (I := I) (f := f) A n x G k j es t c h a v z eq
    refine V19BootProofCapacity.envelope_le (T.trans ?_) (B.trans ?_) <;> gcongr

end
end OwfCommit.V19BootProofTable
