import V19LastProofTrial
import V19LastProofSend
import V19LastProofOutput
import V19BridgeProofAvailable

/-! The last physical routines preserve both opening scores for every
reachable input. In particular the terminal reduction incurs no loss. -/
namespace OwfCommit.V19LastProofClose

open ClassicalInteraction
open V19StackProofCode (Word)
open V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofMul
open V19RoutineProofFlush (fits_of_computes)
open V19RoutineProofPair (pack pair pack_len)
open V19RoutineProofScan (project prefixLen wrap)
open V19RoutineProofPredicate (natLt iteWord)
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine)
open V19DecodeProofList (Commands)
open V19HonestProofBits (len)
open V19GateStream (rawStep)
open V19DecodeProofWalk (Steps)
open V19ScheduleProofPlan (Plan pad pad_read bytes bytes_length)
open V19CoherentProofShape (Setup physical bits of_bits zeroes)
open V19BootProofScript (History)
open V19BootProofTape (Tape)
open V19CircuitProofTable (room lift source extended)
open V19RoutineProofSlice (take drop)
open V19RoutineProofTable (Given table)
open V19RoutineProofLoop (Range)
open V19RoutineProofSum (numEq)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 2300
open ArgumentReduction NativeSenderOpening ProverInstruments GraphInteraction HamiltonianProtocol
open V19BridgeProofProgram (EndInput)
open V19BridgeProofJobs (gateBytes)
open V19SharedOpeningProgram (Program uniformFamily uniformGenerators uniformGenerator_polynomial)
open V19NPStreamSource (Frame)
open V19UniformSender (memory width)
open V19LastProofSupport (Seen)
open V19LastProofSuffix (script historyWidth calls Output)
open V19NPRowCodec (encodeTranscript)
open V19LastProofTicket (Ticket)
open V19GuardProofBasic (pos Traces)
open V19BootProofRow (Public)
open V19LastProofUniform (Generated)
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19OpeningRequestBudget (queryLimit)
open V19BridgeProofFields (parameter transcript)

set_option allowUnsafeReducibility true in
attribute [local reducible] V19NPGenerator.install V19SharedOpeningProgram.uniformFamily
  ProverInstruments.Family.machines

attribute [local irreducible] V19Grid.schedule

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (D : WitnessPreservingReduction K R) {I : Index F} {f : FunctionFamily d}
  (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
  (C : Code I) (W : WidthCode d) (A : Program R)
local notation "key" => I.wire

local notation "U" => uniformFamily R
local notation "gen" => @uniformGenerators R
local notation "len₀" => @uniformGenerator_polynomial R
local notation "P" => V19PublicTheorem.protocol key f
local notation "rule" => V19Abort.rule key f
local notation "E" => EndInput D key f A
local notation "N" => (fun i : E => i.n)
local notation "T" => (fun i : E => i.x.transcript)
local notation "C₀" => (fun i : E => (i.x.control : Word))
local notation "V" => gateBytes N T C₀
local notation "Q" => (fun i : E => width A.toHardware i.n)
local notation "L" => (fun i : E => historyWidth A P i.n)

local notation "addr" => V19LastProofSite.slot D key f A
local notation "g" => V19LastProofSite.saved D key f A
local notation "steps₀" => V19LastProofSite.steps D key f A
local notation "J" => Ticket L steps₀
local notation "script₀" => V19LastProofSite.source D key f A
local notation "out" => V19LastProofSite.outcome D key f A

open V19LastProofTrial (job Correct)
open V19LastProofTicket (scale)
open V19LastProofFamily (shape zTest Allocation)
open V19LastProofEmit (Writes)
open V19LastProofPlan (plan)
open V19LastProofSite (describe)
open V19LastProofCode (branch)
open V19CoherentProofStage (ComputesPlan)
open V19BootProofPanel (setup)
open V19CHVBranchTransport (embed)
open V19PathProofTree (traces)
open V19BridgeProofCode (Last)
open V19BridgeProofAvailable (Closes)
open V19BridgeProofProgram (Receives Terminal)
open V19BridgeProofPad (extend)
open Filter

local notation "V₀" => V19LastProofTicket.key (e := L) (t := steps₀) V
local notation "jobs" => job (I := I) (f := f) D A
local notation "ref" => fun i : E => V19OpeningMachineSender.circuit A i.n D key f

section Equality

variable (M : Machine) (G : Correct (I := I) (f := f) D A M)
    {a k : EndInput D I.wire f A → ℕ}
    (B : Allocation (job (I := I) (f := f) D A M)
      (fun i => i.n) (gateBytes (fun i => i.n) (fun i => i.x.transcript) (fun i => i.x.control)) a k)
    (Y : Machine)

local notation "S" => shape N V Q a k steps₀
local notation "result" => V19LastProofSend.test (jobs M) B Y

include G in
theorem physical_score (ok : ∀ i, ComputesPlan (setup S i) Y (plan (jobs M i) (B.covers i)))
    (i : E) (b : Bool) :
    OpeningMixture.score (localTest ((ref) i) P i.n i.x) P i.n b =
      (result i).score P i.n i.x.transcript b i.x.state.density := by
  have spec := describe D key f A i
  have sh := V19LastProofSite.shape D key f A i
  refine (V19LastProofSuffix.local_mean D key f A i.n i.x (addr i) (g i) spec.1 spec.2 b).trans ?_
  refine (V19LastProofRow.exact_paths A P i.n (g i) (addr i) i.x.transcript sh.1 sh.2
    b i.x.state).trans ?_
  refine Eq.trans ?_ (V19LastProofExact.score (jobs M i) (B.covers i)
    (V19BootProofPanel.header S i) Y (ok i) P i.n i.x.transcript b i.x.state.density).symm
  apply Finset.sum_congr rfl
  intro y _
  unfold V19LastProofPaths.pathScore V19LastProofRow.average
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg ((1/4 : ℝ) * ·)
  let z : J := ⟨i,x,⟨V19LastProofColumns.history (jobs M i) (x,y),
    (V19LastProofColumns.history_len (jobs M i) (x,y)).le⟩⟩
  exact (V19LastProofLocal.score (branch (I := I) (f := f) D A z) M (V19LastProofRelease.header (V₀ z)) (G z) P i.n i.x.transcript b
    (embed ((traces (jobs M i).calls (steps₀ i) []).product y) i.x.state.density)).symm

end Equality

def Preserves (k : ℕ → ℕ) (z : ∀ i : E, Last (Q i + k i.n)) : Prop :=
  ∀ i b, OpeningMixture.score (localTest ((ref) i) P i.n i.x) P i.n b =
    OpeningMixture.score ((z i).test i.x.transcript (extend (Q i) (k i.n) i.x.state)) P i.n b

include hf C W in
theorem realize :
    ∃ k : ℕ → ℕ, Computes id V19GateStream.unary (digits k) ∧
      ∃ z : ∀ i : E, Last (Q i + k i.n),
        Receives D key f A k z ∧ Preserves (I := I) (f := f) D A k z := by
  obtain ⟨M,h,w⟩ := V19LastProofTrial.compile D hf C W A
  have d₀ := V19LastProofCode.fields (f := f) D C W A
  have legal := V19LastProofTrial.valid (f := f) (I := I) D A M
  obtain ⟨a,k,B⟩ := V19LastProofFamily.reserve (jobs M) d₀ w legal
  have reads : V19LastProofFamily.Reads (jobs M) N V :=
    @V19LastProofTrial.reads K R d F D I f hf C W A M
  obtain ⟨Y,ok⟩ := V19LastProofFamily.machine (jobs M) d₀ w B reads
  let Z := V19LastProofSend.test (jobs M) B Y
  have gen₀ := V19LastProofSend.write (jobs M) d₀ w B Y
  obtain ⟨k₀,K₀,z,write,score⟩ := V19LastProofOutput.realize
    (n := N) (t := T) (c := C₀) (p := Q) Z d₀.input d₀.security d₀.width gen₀
  refine ⟨k₀,K₀,z,write,?_⟩
  intro i b
  exact (physical_score (I := I) (f := f) D A M h B Y ok i b).trans
    (score i P b i.x.state).symm

theorem gap {k : ℕ → ℕ} (z : ∀ i : E, Last (Q i + k i.n))
    (h : Preserves (I := I) (f := f) D A k z) (i : E) :
    (localTest ((ref) i) P i.n i.x).signedGap P i.n =
      ((z i).test i.x.transcript (extend (Q i) (k i.n) i.x.state)).signedGap P i.n :=
  congrArg₂ (· - ·) (h i false) (h i true)

include hf C W in
theorem closes (t : ℕ) : Closes D key f A t := by
  obtain ⟨k,K₀,z,w,h⟩ := realize D hf C W A
  refine ⟨0,k,K₀,z,w,Eventually.of_forall ?_⟩
  intro n i _
  rw [gap (I := I) (f := f) D A z h i,show inversePower n 0 = 1 from pow_zero _,one_mul]
  exact le_add_of_nonneg_right (by unfold inversePower; positivity)

end
end OwfCommit.V19LastProofClose
