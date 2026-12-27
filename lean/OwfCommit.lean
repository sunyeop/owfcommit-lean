import OwfCommit.Theorems
import OwfCommit.Model.ModelAdequacy
import OwfCommit.Binding.NativeMask
import OwfCommit.Binding.NativePublicAbort
import OwfCommit.Binding.NativeSecurity
import OwfCommit.Binding.NativeTerminalGateCut
import OwfCommit.Arguments.Permutations.PermutationReversibleCircuit
import OwfCommit.Model.UniformMachineBoundary
import OwfCommit.Arguments.Verifiers.ActiveVerifierExact
import OwfCommit.Arguments.Verifiers.ActiveVerifierQuantumExample
import OwfCommit.Circuits.AdaptiveControl.AdaptiveCompilerScopeHash
import OwfCommit.Circuits.AdaptiveControl.AdaptiveInstructionSelectorDictionary
import OwfCommit.Circuits.AdaptiveControl.AdaptiveMismatchReset
import OwfCommit.Extraction.SelectorMass.Width
import OwfCommit.Model.BindingSemantics
import OwfCommit.Extraction.BranchCircuits.Family
import OwfCommit.Extraction.CHV.HonestRow
import OwfCommit.Extraction.CHV.InstrumentPrefix
import OwfCommit.Extraction.CHV.PhysicalCompletion
import OwfCommit.Extraction.CHV.PivotColumnsSupport
import OwfCommit.Extraction.CHV.PivotControllerGateInput
import OwfCommit.Extraction.CHV.PivotControllerPrefix
import OwfCommit.Extraction.CHV.PivotOutcomeNative
import OwfCommit.Extraction.CHV.ProgramEquivalence
import OwfCommit.Extraction.CHV.RegisterCount
import OwfCommit.Recording.Estimates.CMSZBlank
import OwfCommit.Recording.Estimates.CandidateReadout
import OwfCommit.Recording.Estimates.CandidateReadoutRegister
import OwfCommit.Binding.CheckpointMass
import OwfCommit.Circuits.Security.Argument
import OwfCommit.Protocol.CompiledArgument
import OwfCommit.Arguments.Reduction.DirectedStatementEdge
import OwfCommit.Binding.FiniteCommonSender
import OwfCommit.Circuits.Gates.FlagRegister
import OwfCommit.Circuits.Gates.FlagTransducer
import OwfCommit.Recording.RootCircuit.Active
import OwfCommit.Recording.RootCircuit.Columns
import OwfCommit.Recording.RootCircuit.Padded
import OwfCommit.Recording.Roots.FreshRootCompiler
import OwfCommit.Circuits.Gates.GateResultStreamController
import OwfCommit.Circuits.Gates.GateStreamPaddingPayload
import OwfCommit.Hashing.IndexedCircuit.Endpoint
import OwfCommit.Hashing.IndexedWireHashCoherent
import OwfCommit.Arguments.Verifiers.InputSizedGateExample
import OwfCommit.Recording.SourceMeter.Basic
import OwfCommit.Recording.RepairOperations.Portable
import OwfCommit.Opening.OpeningNativeSpare
import OwfCommit.Opening.Framing.Controller
import OwfCommit.Opening.OpeningTerminalFrontEnd
import OwfCommit.Binding.Ordered.OrderedReach
import OwfCommit.Binding.PaddedExecution
import OwfCommit.Extraction.CHV.PhysicalCHVCompiler
import OwfCommit.Circuits.Gates.PhysicalGateCall
import OwfCommit.Extraction.PivotCircuit.Banks
import OwfCommit.Binding.Reduction.PublicCollision
import OwfCommit.Simulation.QueryCompiler.Live
import OwfCommit.Recording.Controller.PaddedReady
import OwfCommit.Recording.Controller.Ready
import OwfCommit.Recording.ResponseSampler.Distance
import OwfCommit.Recording.ResponseSampler.Sampler
import OwfCommit.Recording.Roots.RootLookaheadSector
import OwfCommit.Recording.Roots.RootLookaheadSectorCounter
import OwfCommit.Recording.Roots.RootLookaheadSectorDilation
import OwfCommit.Recording.Roots.RootResetSwap
import OwfCommit.Binding.Reduction.SenderStopping
import OwfCommit.Hashing.TargetReduction.Fair
import OwfCommit.Hashing.TargetReduction.Metered
import OwfCommit.Hashing.TargetReduction.Security
import OwfCommit.Protocol.Traffic.TrafficCursor
import OwfCommit.Protocol.Traffic.TrafficRecords
import OwfCommit.Binding.TriangularTransfer
import OwfCommit.Recording.Roots.UnfilteredTrial
import OwfCommit.Circuits.UniformSecurity
import OwfCommit.Circuits.TranscriptSecurity
import OwfCommit.Circuits.Consequences
import OwfCommit.Circuits.Turing.TMExamples
import OwfCommit.Circuits.PrintedSecurity
import OwfCommit.CircuitTheorems

/-!
# Commitments and statistical zero knowledge

This module imports the complete development. For the main statements,
start with either of the following files.

* `OwfCommit.Theorems` proves the commitment and NP argument theorems for the
  fixed machine model. See `OwfCommit.Theorems.commitments_and_zk`.
* `OwfCommit.CircuitTheorems` gives the statements for uniformly generated
  circuits with classical messages. See `OwfCommit.CircuitTheorems.commitments_and_zk`.

The circuit results compare the induced experiments, including private
registers and reference systems. The statistical bound for the simulator
is a separate conclusion about real and simulated verifier views.
-/
