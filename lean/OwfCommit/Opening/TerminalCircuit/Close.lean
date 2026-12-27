import OwfCommit.Opening.TerminalCircuit.Trial
import OwfCommit.Opening.TerminalCircuit.Send
import OwfCommit.Opening.TerminalCircuit.Output
import OwfCommit.Arguments.Implementation.Available

/-! The last physical routines preserve both opening scores for every
reachable input. In particular the terminal reduction incurs no loss. -/
namespace OwfCommit.TerminalCircuitClose

open ClassicalInteraction
open StackProgramCode (Word)
open StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmPair (pack pair pack_len)
open WordAlgorithmScan (project prefixLen wrap)
open WordAlgorithmPredicate (natLt iteWord)
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine)
open VerifierInputList (Commands)
open HonestImplementationBits (len)
open GateStream (rawStep)
open VerifierInputWalk (Steps)
open RoundSchedulePlan (Plan pad pad_read bytes bytes_length)
open CoherentSimulationShape (Setup physical bits of_bits zeroes)
open ProverInitializationScript (History)
open ProverInitializationTape (Tape)
open GateArithmeticTable (room lift source extended)
open WordAlgorithmSlice (take drop)
open WordAlgorithmTable (Given table)
open WordAlgorithmLoop (Range)
open WordAlgorithmSum (numEq)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 2300
open ArgumentReduction NativeSenderOpening ProverInstruments GraphInteraction HamiltonianProtocol
open ArgumentImplementationProgram (EndInput)
open ArgumentImplementationJobs (gateBytes)
open SharedOpeningProgram (Program uniformFamily uniformGenerators uniformGenerator_polynomial)
open NPStreamSource (Frame)
open SenderMachine (memory width)
open TerminalCircuitSupport (Seen)
open TerminalCircuitSuffix (script historyWidth calls Output)
open NPRowCodec (encodeTranscript)
open TerminalCircuitTicket (Ticket)
open GraphAccessBasic (pos Traces)
open ProverInitializationRow (Public)
open TerminalCircuitUniform (Generated)
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open OpeningRequestBudget (queryLimit)
open ArgumentImplementationFields (parameter transcript)

set_option allowUnsafeReducibility true in
attribute [local reducible] NPGenerator.install SharedOpeningProgram.uniformFamily
  ProverInstruments.Family.machines

attribute [local irreducible] ProtocolGrid.schedule

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (D : WitnessPreservingReduction K R) {I : Index F} {f : FunctionFamily d}
  (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
  (C : Code I) (W : WidthCode d) (A : Program R)
local notation "key" => I.wire

local notation "U" => uniformFamily R
local notation "gen" => @uniformGenerators R
local notation "len₀" => @uniformGenerator_polynomial R
local notation "P" => PublicTheorem.protocol key f
local notation "rule" => ExchangeGrammar.rule key f
local notation "E" => EndInput D key f A
local notation "N" => (fun i : E => i.n)
local notation "T" => (fun i : E => i.x.transcript)
local notation "C₀" => (fun i : E => (i.x.control : Word))
local notation "V" => gateBytes N T C₀
local notation "Q" => (fun i : E => width A.toHardware i.n)
local notation "L" => (fun i : E => historyWidth A P i.n)

local notation "addr" => TerminalCircuitSite.slot D key f A
local notation "g" => TerminalCircuitSite.saved D key f A
local notation "steps₀" => TerminalCircuitSite.steps D key f A
local notation "J" => Ticket L steps₀
local notation "script₀" => TerminalCircuitSite.source D key f A
local notation "out" => TerminalCircuitSite.outcome D key f A

open TerminalCircuitTrial (job Correct)
open TerminalCircuitTicket (scale)
open TerminalCircuitFamily (shape zTest Allocation)
open TerminalCircuitEmit (Writes)
open TerminalCircuitPlan (plan)
open TerminalCircuitSite (describe)
open TerminalCircuitCode (branch)
open CoherentSimulationStage (ComputesPlan)
open ProverInitializationPanel (setup)
open CHVBranchTransport (embed)
open SimulationBranchTree (traces)
open ArgumentImplementationCode (Last)
open ArgumentImplementationAvailable (Closes)
open ArgumentImplementationProgram (Receives Terminal)
open ArgumentImplementationPad (extend)
open Filter

local notation "V₀" => TerminalCircuitTicket.key (e := L) (t := steps₀) V
local notation "jobs" => job (I := I) (f := f) D A
local notation "ref" => fun i : E => OpeningMachineSender.circuit A i.n D key f

section Equality

variable (M : Machine) (G : Correct (I := I) (f := f) D A M)
    {a k : EndInput D I.wire f A → ℕ}
    (B : Allocation (job (I := I) (f := f) D A M)
      (fun i => i.n) (gateBytes (fun i => i.n) (fun i => i.x.transcript) (fun i => i.x.control)) a k)
    (Y : Machine)

local notation "S" => shape N V Q a k steps₀
local notation "result" => TerminalCircuitSend.test (jobs M) B Y

include G in
theorem physical_score (ok : ∀ i, ComputesPlan (setup S i) Y (plan (jobs M i) (B.covers i)))
    (i : E) (b : Bool) :
    OpeningMixture.score (localTest ((ref) i) P i.n i.x) P i.n b =
      (result i).score P i.n i.x.transcript b i.x.state.density := by
  have spec := describe D key f A i
  have sh := TerminalCircuitSite.shape D key f A i
  refine (TerminalCircuitSuffix.local_mean D key f A i.n i.x (addr i) (g i) spec.1 spec.2 b).trans ?_
  refine (TerminalCircuitRow.exact_paths A P i.n (g i) (addr i) i.x.transcript sh.1 sh.2
    b i.x.state).trans ?_
  refine Eq.trans ?_ (TerminalCircuitExact.score (jobs M i) (B.covers i)
    (ProverInitializationPanel.header S i) Y (ok i) P i.n i.x.transcript b i.x.state.density).symm
  apply Finset.sum_congr rfl
  intro y _
  unfold TerminalCircuitPaths.pathScore TerminalCircuitRow.average
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg ((1/4 : ℝ) * ·)
  let z : J := ⟨i,x,⟨TerminalCircuitColumns.history (jobs M i) (x,y),
    (TerminalCircuitColumns.history_len (jobs M i) (x,y)).le⟩⟩
  exact (TerminalCircuitLocal.score (branch (I := I) (f := f) D A z) M (TerminalCircuitRelease.header (V₀ z)) (G z) P i.n i.x.transcript b
    (embed ((traces (jobs M i).calls (steps₀ i) []).product y) i.x.state.density)).symm

end Equality

def Preserves (k : ℕ → ℕ) (z : ∀ i : E, Last (Q i + k i.n)) : Prop :=
  ∀ i b, OpeningMixture.score (localTest ((ref) i) P i.n i.x) P i.n b =
    OpeningMixture.score ((z i).test i.x.transcript (extend (Q i) (k i.n) i.x.state)) P i.n b

include hf C W in
theorem realize :
    ∃ k : ℕ → ℕ, Computes id GateStream.unary (digits k) ∧
      ∃ z : ∀ i : E, Last (Q i + k i.n),
        Receives D key f A k z ∧ Preserves (I := I) (f := f) D A k z := by
  obtain ⟨M,h,w⟩ := TerminalCircuitTrial.compile D hf C W A
  have d₀ := TerminalCircuitCode.fields (f := f) D C W A
  have legal := TerminalCircuitTrial.valid (f := f) (I := I) D A M
  obtain ⟨a,k,B⟩ := TerminalCircuitFamily.reserve (jobs M) d₀ w legal
  have reads : TerminalCircuitFamily.Reads (jobs M) N V :=
    @TerminalCircuitTrial.reads K R d F D I f hf C W A M
  obtain ⟨Y,ok⟩ := TerminalCircuitFamily.machine (jobs M) d₀ w B reads
  let Z := TerminalCircuitSend.test (jobs M) B Y
  have gen₀ := TerminalCircuitSend.write (jobs M) d₀ w B Y
  obtain ⟨k₀,K₀,z,write,score⟩ := TerminalCircuitOutput.realize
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
end OwfCommit.TerminalCircuitClose
