import OwfCommit
import OwfCommit.Theorems
import OwfCommit.Hashing.LengthPreserving.Target
import OwfCommit.Simulation.Coherent.Normalized
import OwfCommit.Simulation.VerifierInput.Endpoint
import OwfCommit.Simulation.RejectedRounds.Endpoint
import OwfCommit.Hashing.LengthPreserving.Endpoint
import OwfCommit.OneWayness.Normalization.Endpoint
import OwfCommit.Arguments.PermutationIndex.Endpoint
import OwfCommit.Protocol.HonestImplementation.Endpoint
import OwfCommit.Protocol.HonestImplementation.Machines
import OwfCommit.Protocol.HonestImplementation.TreeSender
import OwfCommit.Protocol.HonestImplementation.Interpreter
import OwfCommit.Protocol.HonestImplementation.Receiver
import OwfCommit.Protocol.HonestImplementation.Progress
import OwfCommit.Protocol.HonestImplementation.Verifier
import OwfCommit.Protocol.HonestImplementation.Verify
import OwfCommit.Protocol.HonestImplementation.Local
import OwfCommit.Protocol.HonestImplementation.Codec
import OwfCommit.Protocol.HonestImplementation.Public
import OwfCommit.Protocol.HonestImplementation.Primitives
import OwfCommit.Protocol.HonestImplementation.Programs
import OwfCommit.Protocol.HonestImplementation.Toeplitz
import OwfCommit.Protocol.HonestImplementation.Image
import OwfCommit.Hashing.IndexedCircuit.Endpoint
import OwfCommit.Circuits.Arithmetic.Native
import OwfCommit.Protocol.CheckedArgument
import OwfCommit.Machines.WordAlgorithms.Width
import OwfCommit.Extraction.SuccessBound.Trace
import OwfCommit.Opening.Framing.Controller
import OwfCommit.Extraction.SelectorMass.Width
import OwfCommit.Binding.PaddedExecution
import OwfCommit.Extraction.SelectorMass.Mass
import OwfCommit.Opening.OpeningTerminalFrontEnd

/-! Review the types of the conclusions separately from their axiom lists.
The declarations below are printed from the compiled environment. -/
open OwfCommit
set_option pp.proofs false

-- Check the final implications in fixed models.
#check Theorems.commitments_and_zk
#print axioms Theorems.commitments_and_zk
#check Theorems.bit_commitment
#check Theorems.np_argument
#check Theorems.bit_commitment_and_np_argument
#check Theorems.string_commitment
#check Theorems.polynomial_length_commitment
#check StringCommitment.polynomial_length
#print axioms Theorems.polynomial_length_commitment
#print axioms StringCommitment.polynomial_length
#check Theorems.np_argument_with_readouts
#print axioms Theorems.np_argument_with_readouts
#check Theorems.owf_of_total_evaluator
#check Theorems.exists_owf_iff_total_evaluator
#print axioms Theorems.bit_commitment
#print axioms Theorems.np_argument
#print axioms Theorems.bit_commitment_and_np_argument
#print axioms Theorems.string_commitment
#print axioms Theorems.owf_of_total_evaluator
#print axioms Theorems.exists_owf_iff_total_evaluator

-- The string sender, the opening test and the uniform single-bit reduction.
#print StringCommitment.Generated
#print StringCommitment.Efficient
#print StringCommitment.Correct
#print StringHiding.Hiding
#print StringCommitment.Binding
#print StringCommitment.Uniform
#check StringCommitment.compile_sampled_sender
#check StringCommitment.realized_gap
#check StringCommitment.exists_bit_sender_with_scaled_gap
#check StringCommitment.security_of_bit_commitment
#check StringCommitment.empty_gap
#check StringCommitment.padding_bounds
#print axioms StringCommitment.compile_sampled_sender
#print axioms StringCommitment.exists_bit_sender_with_scaled_gap

-- Classical fields and arbitrary readouts of the retained verifier state.
#print RetainedView.Readouts
#print RetainedView.Argument
#check RetainedView.record_entry
#check RetainedView.discard_record
#check RetainedView.classical_distance
#print axioms RetainedView.classical_distance
#print axioms RetainedView.record_entry
#print axioms RetainedView.discard_record

-- Inspect what the security and verification hypotheses actually quantify.
#print MainClaim
#print IsPostQuantumOWF
#print FixedExecution.sender
#print FixedExecution.execution
#print HonestImplementationTiming.Efficient
#print MachineNP.Verifier
#print MachineNP.IsNP
#print CircuitNP.Verifier
#print CircuitNP.Uniform
#check MachineNP.isNP_iff_uniform_circuits
#check CircuitNP.witness_preserving_reduction
#check CircuitNP.compiler_of_isNP
#print axioms MachineNP.isNP_iff_uniform_circuits
#print axioms CircuitNP.witness_preserving_reduction
#print NPArguments.Argument
#check ProtocolSecurity.wire_commitment
#check ProtocolSecurity.compact_commitment
#check ProtocolSecurity.directed_hamiltonian_argument
#check ProtocolConstructionResponses.responses
#check ProtocolSecurity.uniform_experiments
#check FixedExecutionRun.score

-- Intermediate interfaces used to audit the construction.
#check CheckedCommitment.commitment
#check CheckedArgument.argument
#print TrafficArgument.Conclusion

#print ExtractionBoundGames.BranchTriangle
#print ExtractionBoundScale.Triangle
#check ExtractionBoundTail.zero_depth
#check ExtractionBoundTrace.two_record_norm
#check ExtractionBoundDouble.double_mass
#check ExtractionBoundSupport.terminal_zero
#check ExtractionBoundEndpoint.conditional_triangle
#check ExtractionBoundEndpoint.branch
#check ExtractionBoundEndpoint.lower
#check ExtractionBoundEndpoint.bound
#print axioms ExtractionBoundEndpoint.lower

#print CheckedCommitment.Emitters
#print UniformInverter.Certificate
#check TapeSimulationProgram.copy_eval
#check TapeSimulationRun.run
#check TapeSimulationWidth.selector_small
#check TapeSimulationClock.simulates
#check TapeSimulationSampling.comparison
#check TapeSimulationClosure.security
#print axioms TapeSimulationClosure.security
#check SelectorMassWidth.bounded_width_without_taped_program
#check PaddedFairTape.run_sample
#check PaddedExecution.average
#check SelectorMass.validMass_ge_quarter

#check OpeningTerminalFrontEnd.exists_front_without_vertex_decoder
#check OpeningFramingController.fixed_frame
#print OpeningFramingHardware.Calls
#check OpeningFramingHardware.binary_transfer

#print MeasuredSimulator.Generated
#check StackProgramCompose.compose
#check RewindCompilerTree.gates_eq
#check RewindCompilerAssemble.uniform
#check RewindCompilerEndpoint.compiler
#print RewindCompilerEndpoint.Forward
#check RewindCompilerEndpoint.charged
#check CheckedArgument.argumentFromForward
#print axioms CheckedArgument.argumentFromForward
#check LocalSimulation.matchedTree_exact
#check LocalSimulation.byCalls_iff
#check LocalSimulation.byCalls_of_overlap
#check LocalSimulation.byCalls_of_execution

#print FiniteGateCompiler.Estimates
#check EstimateConcentrationRepeat.repeat_tail
#check RepairBoundCutoff.tail_bound
#check RepairBoundLoop.restore_bound
#check RepairBoundObservation.combined_bound
#check RepairBoundEndpoint.repair
#check RepairBoundEndpoint.estimates
#print axioms RepairBoundEndpoint.estimates
#check HonestImplementationWidth.hash_sizes
#check HonestImplementationMaximum.maximum
#check HonestImplementationCalendar.clocks
#check HonestImplementationCalendar.receiver_eq
#print HonestImplementationPrograms.Calendar
#check HonestImplementationPrograms.build
#check WordAlgorithmTotal.machine
#check HonestImplementationBits.shares
#check HonestImplementationToeplitz.node
#check HonestImplementationToeplitz.mask
#check HonestImplementationImage.from_owf
#check WordAlgorithmFields.parse_eq
#check WordAlgorithmHistory.fromList
#check WordAlgorithmFold.fold
#check HonestImplementationBack.solve_cons
#check HonestImplementationLookup.lookup
#print HonestImplementationPrimitives.Ops
#check HonestImplementationPrimitives.build
#check HonestImplementationPrimitives.label
#print axioms HonestImplementationPrimitives.build
#check HonestImplementationInverse.first_iff
#check HonestImplementationInverse.second_iff
#check HonestImplementationAccount.parent_cost
#check HonestImplementationForest.exact_run
#check HonestImplementationExecute.install
#check HonestImplementationParse.traverse
#check HonestImplementationRead.first_parse
#check HonestImplementationRead.second_parse
#check HonestImplementationPublic.first
#check HonestImplementationPublic.second
#check HonestImplementationPublic.images
#check HonestImplementationStamp.first_iff
#check HonestImplementationStamp.second_iff
#check HonestImplementationStampCode.flag
#check HonestImplementationHeaders.parse
#print HonestImplementationCodec.Canonical
#check HonestImplementationCodec.scheduled
#check HonestImplementationDigits.mid_value
#check HonestImplementationBlueprint.build
#check HonestImplementationSetup.scheduled
#check HonestImplementationChecked.checked
#check HonestImplementationRecorded.accepted
#check HonestImplementationDecoder.sound
#check HonestImplementationLocal.accepts
#print axioms HonestImplementationLocal.accepts
#check HonestImplementationSlots.slot
#check HonestImplementationShares.normal
#check HonestImplementationVerify.verify
#check HonestImplementationStop.valid
#check HonestImplementationStop.verify
#print HonestImplementationWire.RunsOn
#print HonestImplementationWire.Verifies
#check HonestImplementationVerifier.verifier
#print axioms HonestImplementationVerifier.verifier
#check HonestImplementationPlan.generated
#check HonestImplementationReplyWire.reply
#print HonestImplementationWire.Replies
#check HonestImplementationReceiver.receiver
#print axioms HonestImplementationReceiver.receiver
#check HonestImplementationProgress.step
#check HonestImplementationProcess.run
#check HonestImplementationSpace.prefix_cost
#check HonestImplementationInterpreter.send
#check HonestImplementationInterpreter.completion
#print axioms HonestImplementationInterpreter.execute
#print axioms HonestImplementationTreeSender.open₂
#print axioms HonestImplementationMachines.machines
#print axioms HonestImplementationEndpoint.commitment
#print axioms PermutationIndexEndpoint.argument
#print axioms NormalizationEndpoint.argument
#print axioms LengthPreservingHashEndpoint.length_preserving
#print axioms RejectedRoundEndpoint.argument
#print axioms VerifierInputEndpoint.controller
#check CoherentSimulationCore.exactBranch
#print axioms CoherentSimulationCore.exactBranch
#check CoherentSimulationNormalized.simulator
#print axioms CoherentSimulationNormalized.simulator
#check CoherentSimulationNormalized.argument
#print axioms CoherentSimulationNormalized.argument
#check VerifierInputEndpoint.controller
#check RejectedRoundEndpoint.argument
#check LengthPreservingHashEndpoint.length_preserving
#check NormalizationEndpoint.argument
#check PermutationIndexEndpoint.argument
#check LengthNormalization.exists_owf_with_total_evaluator
#print LengthPreservingHashEndpoint.Instance
#check LengthPreservingHashGame.reduction
#print axioms LengthPreservingHashGame.reduction
#check LengthPreservingHashTarget.target
#print axioms LengthPreservingHashTarget.target
#print axioms LengthNormalization.exists_owf_with_total_evaluator
#check NormalizationEndpoint.honest
#print axioms NormalizationEndpoint.honest
#check NormalizationEndpoint.commitment
#print axioms NormalizationEndpoint.commitment
#check HonestImplementationEndpoint.commitment
#check HonestImplementationMachines.machines
#check HonestImplementationTreeSender.open₂
#print axioms HonestImplementationRead.first_parse
#print axioms HonestImplementationRead.second_parse
#print axioms HonestImplementationImage.from_owf
#print axioms HonestImplementationPrograms.build
#check WordAlgorithmInvoke.computes
#check WordAlgorithmLoop.iterate
#check WordAlgorithmWidth.uniform
#print axioms WordAlgorithmWidth.uniform
#check GateArithmeticXor.run_reference_entry
#check GateArithmeticXor.resources
#check GateArithmeticSchedule.encoding
#check GateArithmeticEmit.uniform
#check GateArithmeticNative.of_owf
#print axioms GateArithmeticNative.of_owf
#print IndexedWireHash.Code
#check IndexedHashCircuitMachine.uniform
#check IndexedHashCircuitCoherent.honest
#check IndexedHashCircuitEndpoint.uniform
#check IndexedHashCircuitEndpoint.decoded
#check IndexedHashCircuitEndpoint.coherent
#print axioms IndexedHashCircuitEndpoint.coherent
#print NativePreparedCommitment.InterpreterTarget
#print NativeTargetHash.ClassicalTargetReduction
#print axioms CheckedCommitment.commitment
#print axioms CheckedArgument.argument

-- Uniform circuit declarations and public theorem types.
#print OwfCommit.CanonicalCircuit.Family
#print OwfCommit.CanonicalCircuit.Family.answers
#print OwfCommit.CanonicalCircuit.Family.success
#print OwfCommit.CanonicalCircuit.Evaluated
#print OwfCommit.CanonicalCircuit.Hard
#print OwfCommit.CanonicalCircuit.OWF
#print OwfCommit.UniformTuringMachine.Polynomial
#print OwfCommit.UniformTuringMachine.Runs
#print OwfCommit.FrontierCircuit.alphabet
#print OwfCommit.FrontierCircuit.Control.Static
#print OwfCommit.FrontierCircuit.Control.Implements
#print OwfCommit.FrontierCircuit.Device
#print OwfCommit.FrontierCircuit.Device.FalseProver
#print OwfCommit.FrontierCircuit.Device.Security
#print OwfCommit.FrontierCircuit.Device.Logged
#print OwfCommit.FrontierCircuit.Simulation.Physical
#print OwfCommit.FrontierCircuit.Strings.Results
#print OwfCommit.FrontierCircuit.Honest.Argument
#print OwfCommit.UniformCircuitSecurity.Argument
#print OwfCommit.UniformCircuitSecurity.Evaluation
#print OwfCommit.UniformCircuitSecurity.Replay
#print OwfCommit.UniformCircuitSecurity.Labels
#print OwfCommit.UniformCircuitSecurity.Result
#print OwfCommit.TranscriptBuffer.Scheduled
#print OwfCommit.CanonicalCircuit.Admissible
#print OwfCommit.CanonicalCircuit.PrintedHard
#print OwfCommit.CanonicalCircuit.execute
#print OwfCommit.FlaggedInverter.Flagged
#print OwfCommit.FlaggedInverter.Flagged.run
#print OwfCommit.FlaggedInverter.Hard
#print OwfCommit.CircuitOracle.Realizes
#print OwfCommit.CircuitFeedforward.Generated
#print OwfCommit.CircuitFeedforward.Parsed
#print OwfCommit.CircuitContinuation.Equivalent
#print OwfCommit.AdaptiveSender.Family
#print OwfCommit.AdaptiveSender.Physical
#print OwfCommit.AdaptiveSender.Family.Cost
#print OwfCommit.CircuitAdaptiveSource.Source
#print OwfCommit.CircuitAdaptiveSource.Source.FalseOnly
#print OwfCommit.CircuitAdaptiveGraph.Prover
#print OwfCommit.CircuitAdaptiveGraph.Prover.Efficient
#print OwfCommit.AdaptiveVerifier.Family
#print OwfCommit.AdaptiveVerifier.Security
#print OwfCommit.AdaptiveVerifier.Logged
#print OwfCommit.UniformCircuitSecurity.Adaptive
#print OwfCommit.TranscriptBridge.Terminal.Complete
#print OwfCommit.TranscriptBridge.Terminal.Public
#check OwfCommit.GateProgramSecurity.security_from_gate_programs
#print axioms OwfCommit.GateProgramSecurity.security_from_gate_programs
#check OwfCommit.GateProgramSecurity.of_machine
#print axioms OwfCommit.GateProgramSecurity.of_machine
#check OwfCommit.CircuitInverter.evaluated_iff
#print axioms OwfCommit.CircuitInverter.evaluated_iff
#check OwfCommit.CircuitInverter.law_iff
#print axioms OwfCommit.CircuitInverter.law_iff
#check OwfCommit.CircuitInverter.oneWay_iff
#print axioms OwfCommit.CircuitInverter.oneWay_iff
#check OwfCommit.CircuitInverter.existence_iff
#print axioms OwfCommit.CircuitInverter.existence_iff
#check OwfCommit.CircuitBoolean.direct_machine_iff
#print axioms OwfCommit.CircuitBoolean.direct_machine_iff
#check OwfCommit.CircuitBoolean.Clock.hidden_parameter_separation
#print axioms OwfCommit.CircuitBoolean.Clock.hidden_parameter_separation
#check OwfCommit.CircuitModel.Controller.exact_interface
#print axioms OwfCommit.CircuitModel.Controller.exact_interface
#check OwfCommit.CircuitModel.Network.hardware_eq
#print axioms OwfCommit.CircuitModel.Network.hardware_eq
#check OwfCommit.CircuitModel.Network.binding_iff
#print axioms OwfCommit.CircuitModel.Network.binding_iff
#check OwfCommit.CircuitModel.NandProver.strategy_iff
#print axioms OwfCommit.CircuitModel.NandProver.strategy_iff
#check OwfCommit.CircuitModel.NandProver.sound_iff
#print axioms OwfCommit.CircuitModel.NandProver.sound_iff
#check OwfCommit.CircuitModel.NandVerifier.joint_views
#print axioms OwfCommit.CircuitModel.NandVerifier.joint_views
#check OwfCommit.CircuitSelector.network
#print axioms OwfCommit.CircuitSelector.network
#check OwfCommit.CircuitHonest.honest
#print axioms OwfCommit.CircuitHonest.honest
#check OwfCommit.CircuitHonest.argument
#print axioms OwfCommit.CircuitHonest.argument
#check OwfCommit.CircuitDefer.compile_uniform
#print axioms OwfCommit.CircuitDefer.compile_uniform
#check OwfCommit.CircuitSimulator.of_conclusion
#print axioms OwfCommit.CircuitSimulator.of_conclusion
#check OwfCommit.CircuitStringCommitment.nand_binding_iff
#print axioms OwfCommit.CircuitStringCommitment.nand_binding_iff
#check OwfCommit.LengthBridge.generated_iff_binary
#print axioms OwfCommit.LengthBridge.generated_iff_binary
#check OwfCommit.LengthBridge.public_lengths_circuit
#print axioms OwfCommit.LengthBridge.public_lengths_circuit
#check OwfCommit.LengthBridge.separation
#print axioms OwfCommit.LengthBridge.separation
#check OwfCommit.TranscriptBridge.argument
#print axioms OwfCommit.TranscriptBridge.argument
#check OwfCommit.TranscriptBridge.full_bound
#print axioms OwfCommit.TranscriptBridge.full_bound
#check OwfCommit.TranscriptBridge.recovery_iff
#print axioms OwfCommit.TranscriptBridge.recovery_iff
#check OwfCommit.GateProgramSecurity.standard
#print axioms OwfCommit.GateProgramSecurity.standard
#check OwfCommit.GateProgramSecurity.total
#print axioms OwfCommit.GateProgramSecurity.total
#check OwfCommit.GateProgramSecurity.one_processor
#print axioms OwfCommit.GateProgramSecurity.one_processor
#check OwfCommit.CircuitTMReverse.run_compile
#print axioms OwfCommit.CircuitTMReverse.run_compile
#check OwfCommit.CircuitTMReverse.stack_program
#print axioms OwfCommit.CircuitTMReverse.stack_program
#check OwfCommit.CircuitTMReverse.uniform_iff
#print axioms OwfCommit.CircuitTMReverse.uniform_iff
#check OwfCommit.CircuitTMReverse.ArrayNetwork.binding_machine_iff
#print axioms OwfCommit.CircuitTMReverse.ArrayNetwork.binding_machine_iff
#check OwfCommit.CircuitTMReverse.ArrayNetwork.sound_iff
#print axioms OwfCommit.CircuitTMReverse.ArrayNetwork.sound_iff
#check OwfCommit.CircuitTMReverse.ArrayNetwork.joint_views
#print axioms OwfCommit.CircuitTMReverse.ArrayNetwork.joint_views
#check OwfCommit.CircuitTMReverse.ArrayNetwork.transfer_logged
#print axioms OwfCommit.CircuitTMReverse.ArrayNetwork.transfer_logged
#check OwfCommit.UniformTuringMachine.external_iff_direct
#print axioms OwfCommit.UniformTuringMachine.external_iff_direct
#check OwfCommit.UniformTuringMachine.unary_iff
#print axioms OwfCommit.UniformTuringMachine.unary_iff
#check OwfCommit.UniformTuringMachine.network_iff
#print axioms OwfCommit.UniformTuringMachine.network_iff
#check OwfCommit.UniformTuringMachine.interface_iff
#print axioms OwfCommit.UniformTuringMachine.interface_iff
#check OwfCommit.UniformTuringMachine.prover_iff
#print axioms OwfCommit.UniformTuringMachine.prover_iff
#check OwfCommit.UniformTuringMachine.exact_time
#print axioms OwfCommit.UniformTuringMachine.exact_time
#check OwfCommit.UniformTuringMachine.Back.run
#print axioms OwfCommit.UniformTuringMachine.Back.run
#check OwfCommit.UniformTuringMachine.public_disjoint
#print axioms OwfCommit.UniformTuringMachine.public_disjoint
#check OwfCommit.UniformTuringMachine.simulator_layouts
#print axioms OwfCommit.UniformTuringMachine.simulator_layouts
#check OwfCommit.CircuitDefer.deferred_block
#print axioms OwfCommit.CircuitDefer.deferred_block
#check OwfCommit.CircuitDefer.compile_length
#print axioms OwfCommit.CircuitDefer.compile_length
#check OwfCommit.CircuitDefer.port_selected
#print axioms OwfCommit.CircuitDefer.port_selected
#check OwfCommit.CircuitBasis.action
#print axioms OwfCommit.CircuitBasis.action
#check OwfCommit.CircuitBasis.coherent_action
#print axioms OwfCommit.CircuitBasis.coherent_action
#check OwfCommit.CircuitBasis.randomized_joint
#print axioms OwfCommit.CircuitBasis.randomized_joint
#check OwfCommit.CircuitStandard.law_iff
#print axioms OwfCommit.CircuitStandard.law_iff
#check OwfCommit.CircuitStandard.adaptive_law_iff
#print axioms OwfCommit.CircuitStandard.adaptive_law_iff
#check OwfCommit.CircuitStandard.total_iff
#print axioms OwfCommit.CircuitStandard.total_iff
#check OwfCommit.CircuitStandard.existence_iff
#print axioms OwfCommit.CircuitStandard.existence_iff
#check OwfCommit.CircuitStandard.normalized_law_iff
#print axioms OwfCommit.CircuitStandard.normalized_law_iff
#check OwfCommit.CircuitStandardControl.compile
#print axioms OwfCommit.CircuitStandardControl.compile
#check OwfCommit.CircuitStandardControl.Block.Implements.joint
#print axioms OwfCommit.CircuitStandardControl.Block.Implements.joint
#check OwfCommit.CircuitStandardControl.Block.roundtrip
#print axioms OwfCommit.CircuitStandardControl.Block.roundtrip
#check OwfCommit.CircuitAdaptiveInverter.code_law_iff
#print axioms OwfCommit.CircuitAdaptiveInverter.code_law_iff
#check OwfCommit.CircuitInverterBudget.Design.all_sizes
#print axioms OwfCommit.CircuitInverterBudget.Design.all_sizes
#check OwfCommit.CircuitInverterBudget.adaptive_execute
#print axioms OwfCommit.CircuitInverterBudget.adaptive_execute
#check OwfCommit.CircuitModel.Network.compile
#print axioms OwfCommit.CircuitModel.Network.compile
#check OwfCommit.CircuitModel.Network.joint_views
#print axioms OwfCommit.CircuitModel.Network.joint_views
#check OwfCommit.CircuitModel.Network.logged
#print axioms OwfCommit.CircuitModel.Network.logged
#check OwfCommit.CircuitModel.Network.compile_graph
#print axioms OwfCommit.CircuitModel.Network.compile_graph
#check OwfCommit.CircuitModel.Network.gaps
#print axioms OwfCommit.CircuitModel.Network.gaps
#check OwfCommit.CircuitModel.NandVerifier.cover
#print axioms OwfCommit.CircuitModel.NandVerifier.cover
#check OwfCommit.CircuitSimulator.Algorithm.fixed
#print axioms OwfCommit.CircuitSimulator.Algorithm.fixed
#check OwfCommit.CircuitSimulator.round_exact
#print axioms OwfCommit.CircuitSimulator.round_exact
#check OwfCommit.CircuitSimulator.graph_exact
#print axioms OwfCommit.CircuitSimulator.graph_exact
#check OwfCommit.CircuitSimulator.Implementation.joint
#print axioms OwfCommit.CircuitSimulator.Implementation.joint
#check OwfCommit.CircuitSimulator.Implementation.distance
#print axioms OwfCommit.CircuitSimulator.Implementation.distance
#check OwfCommit.CircuitInteractionCost.Bit.constructed
#print axioms OwfCommit.CircuitInteractionCost.Bit.constructed
#check OwfCommit.CircuitInteractionCost.Graph.constructed
#print axioms OwfCommit.CircuitInteractionCost.Graph.constructed
#check OwfCommit.CircuitVerifierCost.worst_case
#print axioms OwfCommit.CircuitVerifierCost.worst_case
#check OwfCommit.FrontierCircuit.security_from_frontier_circuits
#print axioms OwfCommit.FrontierCircuit.security_from_frontier_circuits
#check OwfCommit.FrontierCircuit.law_iff
#print axioms OwfCommit.FrontierCircuit.law_iff
#check OwfCommit.FrontierCircuit.exact_iff
#print axioms OwfCommit.FrontierCircuit.exact_iff
#check OwfCommit.FrontierCircuit.existence_iff
#print axioms OwfCommit.FrontierCircuit.existence_iff
#check OwfCommit.FrontierCircuit.Family.answers_eq
#print axioms OwfCommit.FrontierCircuit.Family.answers_eq
#check OwfCommit.FrontierCircuit.interpret_matrix
#print axioms OwfCommit.FrontierCircuit.interpret_matrix
#check OwfCommit.FrontierCircuit.alphabet_iff
#print axioms OwfCommit.FrontierCircuit.alphabet_iff
#check OwfCommit.FrontierCircuit.matrix
#print axioms OwfCommit.FrontierCircuit.matrix
#check OwfCommit.FrontierCircuit.measured
#print axioms OwfCommit.FrontierCircuit.measured
#check OwfCommit.FrontierCircuit.same_parser
#print axioms OwfCommit.FrontierCircuit.same_parser
#check OwfCommit.FrontierCircuit.operator_eq
#print axioms OwfCommit.FrontierCircuit.operator_eq
#check OwfCommit.FrontierCircuit.placedArray_exact
#print axioms OwfCommit.FrontierCircuit.placedArray_exact
#check OwfCommit.FrontierCircuit.history_eq
#print axioms OwfCommit.FrontierCircuit.history_eq
#check OwfCommit.FrontierCircuit.postpone_exact
#print axioms OwfCommit.FrontierCircuit.postpone_exact
#check OwfCommit.FrontierCircuit.Control.compile
#print axioms OwfCommit.FrontierCircuit.Control.compile
#check OwfCommit.FrontierCircuit.Control.joint
#print axioms OwfCommit.FrontierCircuit.Control.joint
#check OwfCommit.FrontierCircuit.Control.load
#print axioms OwfCommit.FrontierCircuit.Control.load
#check OwfCommit.FrontierCircuit.Device.binding_machine_iff
#print axioms OwfCommit.FrontierCircuit.Device.binding_machine_iff
#check OwfCommit.FrontierCircuit.Device.sender
#print axioms OwfCommit.FrontierCircuit.Device.sender
#check OwfCommit.FrontierCircuit.Device.false_strategy_iff
#print axioms OwfCommit.FrontierCircuit.Device.false_strategy_iff
#check OwfCommit.FrontierCircuit.Device.experiments
#print axioms OwfCommit.FrontierCircuit.Device.experiments
#check OwfCommit.FrontierCircuit.Device.sound_iff
#print axioms OwfCommit.FrontierCircuit.Device.sound_iff
#check OwfCommit.FrontierCircuit.Device.compile
#print axioms OwfCommit.FrontierCircuit.Device.compile
#check OwfCommit.FrontierCircuit.Device.transfer
#print axioms OwfCommit.FrontierCircuit.Device.transfer
#check OwfCommit.FrontierCircuit.Device.joint_views
#print axioms OwfCommit.FrontierCircuit.Device.joint_views
#check OwfCommit.FrontierCircuit.Device.logged
#print axioms OwfCommit.FrontierCircuit.Device.logged
#check OwfCommit.FrontierCircuit.Device.full_marginal
#print axioms OwfCommit.FrontierCircuit.Device.full_marginal
#check OwfCommit.FrontierCircuit.Device.buffers
#print axioms OwfCommit.FrontierCircuit.Device.buffers
#check OwfCommit.FrontierCircuit.Device.scheduled
#print axioms OwfCommit.FrontierCircuit.Device.scheduled
#check OwfCommit.FrontierCircuit.Device.sender_cost
#print axioms OwfCommit.FrontierCircuit.Device.sender_cost
#check OwfCommit.FrontierCircuit.Device.prover_cost
#print axioms OwfCommit.FrontierCircuit.Device.prover_cost
#check OwfCommit.FrontierCircuit.Device.verifier_cost
#print axioms OwfCommit.FrontierCircuit.Device.verifier_cost
#check OwfCommit.FrontierCircuit.Simulation.generated
#print axioms OwfCommit.FrontierCircuit.Simulation.generated
#check OwfCommit.FrontierCircuit.Simulation.source_eq
#print axioms OwfCommit.FrontierCircuit.Simulation.source_eq
#check OwfCommit.FrontierCircuit.Simulation.physical
#print axioms OwfCommit.FrontierCircuit.Simulation.physical
#check OwfCommit.FrontierCircuit.Strings.results
#print axioms OwfCommit.FrontierCircuit.Strings.results
#check OwfCommit.FrontierCircuit.Strings.branch
#print axioms OwfCommit.FrontierCircuit.Strings.branch
#check OwfCommit.FrontierCircuit.Strings.binary_iff
#print axioms OwfCommit.FrontierCircuit.Strings.binary_iff
#check OwfCommit.FrontierCircuit.Strings.binding_iff
#print axioms OwfCommit.FrontierCircuit.Strings.binding_iff
#check OwfCommit.FrontierCircuit.Strings.mean_square_iff
#print axioms OwfCommit.FrontierCircuit.Strings.mean_square_iff
#check OwfCommit.FrontierCircuit.Strings.gap_eq
#print axioms OwfCommit.FrontierCircuit.Strings.gap_eq
#check OwfCommit.FrontierCircuit.Honest.public_iff
#print axioms OwfCommit.FrontierCircuit.Honest.public_iff
#check OwfCommit.FrontierCircuit.Honest.Program.joint
#print axioms OwfCommit.FrontierCircuit.Honest.Program.joint
#check OwfCommit.FrontierCircuit.Honest.commitment_iff
#print axioms OwfCommit.FrontierCircuit.Honest.commitment_iff
#check OwfCommit.FrontierCircuit.Honest.argument_iff
#print axioms OwfCommit.FrontierCircuit.Honest.argument_iff
#check OwfCommit.FrontierCircuit.Honest.CommitmentCode.bit_time
#print axioms OwfCommit.FrontierCircuit.Honest.CommitmentCode.bit_time
#check OwfCommit.FrontierCircuit.Honest.CommitmentCode.string_time
#print axioms OwfCommit.FrontierCircuit.Honest.CommitmentCode.string_time
#check OwfCommit.FrontierCircuit.Honest.ArgumentCode.accepts
#print axioms OwfCommit.FrontierCircuit.Honest.ArgumentCode.accepts
#check OwfCommit.FrontierCircuit.Honest.ArgumentCode.pathwise
#print axioms OwfCommit.FrontierCircuit.Honest.ArgumentCode.pathwise
#check OwfCommit.FrontierCircuit.Honest.ArgumentCode.charged
#print axioms OwfCommit.FrontierCircuit.Honest.ArgumentCode.charged
#check OwfCommit.FrontierCircuit.Honest.ArgumentCode.forget_cost
#print axioms OwfCommit.FrontierCircuit.Honest.ArgumentCode.forget_cost
#check OwfCommit.CircuitClassical.compile_xor
#print axioms OwfCommit.CircuitClassical.compile_xor
#check OwfCommit.CircuitClassical.Correct.law_eq
#print axioms OwfCommit.CircuitClassical.Correct.law_eq
#check OwfCommit.CircuitClassical.XorOracle.native
#print axioms OwfCommit.CircuitClassical.XorOracle.native
#check OwfCommit.CircuitClassical.XorOracle.joint
#print axioms OwfCommit.CircuitClassical.XorOracle.joint
#check OwfCommit.CircuitClassical.XorOracle.uncompute
#print axioms OwfCommit.CircuitClassical.XorOracle.uncompute
#check OwfCommit.CircuitLabel.security
#print axioms OwfCommit.CircuitLabel.security
#check OwfCommit.CircuitLabel.Implementation.physical_wire
#print axioms OwfCommit.CircuitLabel.Implementation.physical_wire
#check OwfCommit.CircuitLabel.Implementation.full_joint
#print axioms OwfCommit.CircuitLabel.Implementation.full_joint
#check OwfCommit.CircuitLabel.Implementation.binding_iff
#print axioms OwfCommit.CircuitLabel.Implementation.binding_iff
#check OwfCommit.CircuitLabel.Implementation.total
#print axioms OwfCommit.CircuitLabel.Implementation.total
#check OwfCommit.CircuitExchange.joint
#print axioms OwfCommit.CircuitExchange.joint
#check OwfCommit.CircuitExchange.twice
#print axioms OwfCommit.CircuitExchange.twice
#check OwfCommit.CircuitExchange.uniform
#print axioms OwfCommit.CircuitExchange.uniform
#check OwfCommit.CanonicalCircuit.Layout.measured
#print axioms OwfCommit.CanonicalCircuit.Layout.measured
#check OwfCommit.CanonicalCircuit.Layout.exact_output
#print axioms OwfCommit.CanonicalCircuit.Layout.exact_output
#check OwfCommit.CanonicalCircuit.Family.fixed
#print axioms OwfCommit.CanonicalCircuit.Family.fixed
#check OwfCommit.CanonicalCircuit.Family.polynomial
#print axioms OwfCommit.CanonicalCircuit.Family.polynomial
#check OwfCommit.CanonicalCircuit.Family.toFrontier_answers
#print axioms OwfCommit.CanonicalCircuit.Family.toFrontier_answers
#check OwfCommit.CanonicalCircuit.Family.ofFrontier_answers
#print axioms OwfCommit.CanonicalCircuit.Family.ofFrontier_answers
#check OwfCommit.CanonicalCircuit.Family.toFrontier_size
#print axioms OwfCommit.CanonicalCircuit.Family.toFrontier_size
#check OwfCommit.CanonicalCircuit.Family.ofFrontier_size
#print axioms OwfCommit.CanonicalCircuit.Family.ofFrontier_size
#check OwfCommit.CanonicalCircuit.law_iff
#print axioms OwfCommit.CanonicalCircuit.law_iff
#check OwfCommit.CanonicalCircuit.owf_iff
#print axioms OwfCommit.CanonicalCircuit.owf_iff
#check OwfCommit.CanonicalCircuit.exact_iff
#print axioms OwfCommit.CanonicalCircuit.exact_iff
#check OwfCommit.CanonicalCircuit.existence_iff
#print axioms OwfCommit.CanonicalCircuit.existence_iff
#check OwfCommit.UniformCircuitSecurity.security_from_uniform_circuits
#print axioms OwfCommit.UniformCircuitSecurity.security_from_uniform_circuits
#check OwfCommit.UniformCircuitSecurity.of_existence
#print axioms OwfCommit.UniformCircuitSecurity.of_existence
#check OwfCommit.UniformCircuitSecurity.argument_iff
#print axioms OwfCommit.UniformCircuitSecurity.argument_iff
#check OwfCommit.UniformCircuitSecurity.one_processor
#print axioms OwfCommit.UniformCircuitSecurity.one_processor
#check OwfCommit.UniformCircuitSecurity.evaluation_iff
#print axioms OwfCommit.UniformCircuitSecurity.evaluation_iff
#check OwfCommit.UniformCircuitSecurity.replay
#print axioms OwfCommit.UniformCircuitSecurity.replay
#check OwfCommit.LengthBridge.generated_iff_length
#print axioms OwfCommit.LengthBridge.generated_iff_length
#check OwfCommit.LengthBridge.binding_iff_mean_square
#print axioms OwfCommit.LengthBridge.binding_iff_mean_square
#check OwfCommit.LengthBridge.binding_iff_envelope
#print axioms OwfCommit.LengthBridge.binding_iff_envelope
#check OwfCommit.LengthBridge.binding_iff_full_sender
#print axioms OwfCommit.LengthBridge.binding_iff_full_sender
#check OwfCommit.CircuitPublicLength.separation
#print axioms OwfCommit.CircuitPublicLength.separation
#check OwfCommit.TranscriptBridge.erased_bit
#print axioms OwfCommit.TranscriptBridge.erased_bit
#check OwfCommit.TranscriptBridge.predicted_distance
#print axioms OwfCommit.TranscriptBridge.predicted_distance
#check OwfCommit.TranscriptBridge.full_marginal
#print axioms OwfCommit.TranscriptBridge.full_marginal
#check OwfCommit.TranscriptBuffer.one_processor
#print axioms OwfCommit.TranscriptBuffer.one_processor
#check OwfCommit.TranscriptBuffer.public_network_buffers
#print axioms OwfCommit.TranscriptBuffer.public_network_buffers
#check OwfCommit.TranscriptBuffer.circuit_replay
#print axioms OwfCommit.TranscriptBuffer.circuit_replay
#check OwfCommit.TranscriptBuffer.decodes_iff
#print axioms OwfCommit.TranscriptBuffer.decodes_iff
#check OwfCommit.TranscriptBuffer.predictions_iff
#print axioms OwfCommit.TranscriptBuffer.predictions_iff
#check OwfCommit.TranscriptBuffer.Processor.generate
#print axioms OwfCommit.TranscriptBuffer.Processor.generate
#check OwfCommit.TranscriptBuffer.network_marginal
#print axioms OwfCommit.TranscriptBuffer.network_marginal
#check OwfCommit.CanonicalCircuit.decode_iff
#print axioms OwfCommit.CanonicalCircuit.decode_iff
#check OwfCommit.CanonicalCircuit.readCircuit_eq
#print axioms OwfCommit.CanonicalCircuit.readCircuit_eq
#check OwfCommit.CanonicalCircuit.decode_time
#print axioms OwfCommit.CanonicalCircuit.decode_time
#check OwfCommit.CanonicalCircuit.portCheck_time
#print axioms OwfCommit.CanonicalCircuit.portCheck_time
#check OwfCommit.CanonicalCircuit.readCircuit_time
#print axioms OwfCommit.CanonicalCircuit.readCircuit_time
#check OwfCommit.CanonicalCircuit.checked_bytes_iff
#print axioms OwfCommit.CanonicalCircuit.checked_bytes_iff
#check OwfCommit.CanonicalCircuit.Family.execute_serialized
#print axioms OwfCommit.CanonicalCircuit.Family.execute_serialized
#check OwfCommit.CanonicalCircuit.Family.serialized_injective
#print axioms OwfCommit.CanonicalCircuit.Family.serialized_injective
#check OwfCommit.CanonicalCircuit.admissible_repair
#print axioms OwfCommit.CanonicalCircuit.admissible_repair
#check OwfCommit.CanonicalCircuit.answers_repair
#print axioms OwfCommit.CanonicalCircuit.answers_repair
#check OwfCommit.CanonicalCircuit.score_repair
#print axioms OwfCommit.CanonicalCircuit.score_repair
#check OwfCommit.CanonicalCircuit.printed_iff
#print axioms OwfCommit.CanonicalCircuit.printed_iff
#check OwfCommit.CanonicalCircuit.printed_exact
#print axioms OwfCommit.CanonicalCircuit.printed_exact
#check OwfCommit.FlaggedInverter.Flagged.ofFrontier_run
#print axioms OwfCommit.FlaggedInverter.Flagged.ofFrontier_run
#check OwfCommit.FlaggedInverter.Flagged.toFrontier_run
#print axioms OwfCommit.FlaggedInverter.Flagged.toFrontier_run
#check OwfCommit.FlaggedInverter.Flagged.ofFrontier_bits
#print axioms OwfCommit.FlaggedInverter.Flagged.ofFrontier_bits
#check OwfCommit.FlaggedInverter.Flagged.toFrontier_bits
#print axioms OwfCommit.FlaggedInverter.Flagged.toFrontier_bits
#check OwfCommit.FlaggedInverter.law_iff
#print axioms OwfCommit.FlaggedInverter.law_iff
#check OwfCommit.FlaggedInverter.adaptive_law_iff
#print axioms OwfCommit.FlaggedInverter.adaptive_law_iff
#check OwfCommit.FlaggedInverter.total_iff
#print axioms OwfCommit.FlaggedInverter.total_iff
#check OwfCommit.FlaggedInverter.exact_iff
#print axioms OwfCommit.FlaggedInverter.exact_iff
#check OwfCommit.CircuitOracle.access
#print axioms OwfCommit.CircuitOracle.access
#check OwfCommit.CircuitOracle.Realizes.run
#print axioms OwfCommit.CircuitOracle.Realizes.run
#check OwfCommit.CircuitOracle.Realizes.joint
#print axioms OwfCommit.CircuitOracle.Realizes.joint
#check OwfCommit.CircuitOracle.Realizes.controlled_joint
#print axioms OwfCommit.CircuitOracle.Realizes.controlled_joint
#check OwfCommit.CircuitOracle.Realizes.twice_joint
#print axioms OwfCommit.CircuitOracle.Realizes.twice_joint
#check OwfCommit.CircuitOracle.U_unitary
#print axioms OwfCommit.CircuitOracle.U_unitary
#check OwfCommit.CircuitOracle.U_adjoint
#print axioms OwfCommit.CircuitOracle.U_adjoint
#check OwfCommit.CircuitOracle.controlled_polynomial
#print axioms OwfCommit.CircuitOracle.controlled_polynomial
#check OwfCommit.CircuitFeedforward.decode_iff
#print axioms OwfCommit.CircuitFeedforward.decode_iff
#check OwfCommit.CircuitFeedforward.trailing
#print axioms OwfCommit.CircuitFeedforward.trailing
#check OwfCommit.CircuitFeedforward.generated_iff
#print axioms OwfCommit.CircuitFeedforward.generated_iff
#check OwfCommit.CircuitFeedforward.delivered_observed
#print axioms OwfCommit.CircuitFeedforward.delivered_observed
#check OwfCommit.CircuitFeedforward.Generated.compile
#print axioms OwfCommit.CircuitFeedforward.Generated.compile
#check OwfCommit.CircuitContinuation.deferred
#print axioms OwfCommit.CircuitContinuation.deferred
#check OwfCommit.CircuitContinuation.Matches.realRound
#print axioms OwfCommit.CircuitContinuation.Matches.realRound
#check OwfCommit.AdaptiveVerifier.Family.compile
#print axioms OwfCommit.AdaptiveVerifier.Family.compile
#check OwfCommit.AdaptiveVerifier.Family.oversized
#print axioms OwfCommit.AdaptiveVerifier.Family.oversized
#check OwfCommit.AdaptiveVerifier.Family.unsupported
#print axioms OwfCommit.AdaptiveVerifier.Family.unsupported
#check OwfCommit.AdaptiveVerifier.Family.target_matches
#print axioms OwfCommit.AdaptiveVerifier.Family.target_matches
#check OwfCommit.AdaptiveVerifier.Family.polynomial
#print axioms OwfCommit.AdaptiveVerifier.Family.polynomial
#check OwfCommit.AdaptiveVerifier.Family.worst_case
#print axioms OwfCommit.AdaptiveVerifier.Family.worst_case
#check OwfCommit.AdaptiveVerifier.Family.source_and_target
#print axioms OwfCommit.AdaptiveVerifier.Family.source_and_target
#check OwfCommit.AdaptiveVerifier.transfer
#print axioms OwfCommit.AdaptiveVerifier.transfer
#check OwfCommit.AdaptiveVerifier.joint
#print axioms OwfCommit.AdaptiveVerifier.joint
#check OwfCommit.AdaptiveVerifier.repeated
#print axioms OwfCommit.AdaptiveVerifier.repeated
#check OwfCommit.AdaptiveVerifier.to_hardware
#print axioms OwfCommit.AdaptiveVerifier.to_hardware
#check OwfCommit.AdaptiveVerifier.capacity
#print axioms OwfCommit.AdaptiveVerifier.capacity
#check OwfCommit.AdaptiveVerifier.logged
#print axioms OwfCommit.AdaptiveVerifier.logged
#check OwfCommit.AdaptiveVerifier.buffers
#print axioms OwfCommit.AdaptiveVerifier.buffers
#check OwfCommit.AdaptiveVerifier.scheduled
#print axioms OwfCommit.AdaptiveVerifier.scheduled
#check OwfCommit.AdaptiveVerifier.Watch.source
#print axioms OwfCommit.AdaptiveVerifier.Watch.source
#check OwfCommit.AdaptiveVerifier.Watch.joint
#print axioms OwfCommit.AdaptiveVerifier.Watch.joint
#check OwfCommit.AdaptiveVerifier.Watch.measured
#print axioms OwfCommit.AdaptiveVerifier.Watch.measured
#check OwfCommit.AdaptiveVerifier.Watch.prediction
#print axioms OwfCommit.AdaptiveVerifier.Watch.prediction
#check OwfCommit.AdaptiveVerifier.Watch.full_event
#print axioms OwfCommit.AdaptiveVerifier.Watch.full_event
#check OwfCommit.AdaptiveVerifier.Watch.full_readout
#print axioms OwfCommit.AdaptiveVerifier.Watch.full_readout
#check OwfCommit.CircuitAdaptiveSource.Source.false_iff_joint
#print axioms OwfCommit.CircuitAdaptiveSource.Source.false_iff_joint
#check OwfCommit.CircuitAdaptiveSource.Source.generate_joint
#print axioms OwfCommit.CircuitAdaptiveSource.Source.generate_joint
#check OwfCommit.CircuitAdaptiveSource.Source.Installed.false_iff
#print axioms OwfCommit.CircuitAdaptiveSource.Source.Installed.false_iff
#check OwfCommit.CircuitAdaptiveSource.Source.Installed.law
#print axioms OwfCommit.CircuitAdaptiveSource.Source.Installed.law
#check OwfCommit.CircuitAdaptiveSource.Source.Installed.strategy
#print axioms OwfCommit.CircuitAdaptiveSource.Source.Installed.strategy
#check OwfCommit.CircuitAdaptiveSource.Source.install
#print axioms OwfCommit.CircuitAdaptiveSource.Source.install
#check OwfCommit.CircuitAdaptiveSource.Source.sample_cost
#print axioms OwfCommit.CircuitAdaptiveSource.Source.sample_cost
#check OwfCommit.CircuitAdaptiveSource.Source.cost
#print axioms OwfCommit.CircuitAdaptiveSource.Source.cost
#check OwfCommit.CircuitAdaptiveSource.Prover.experiment
#print axioms OwfCommit.CircuitAdaptiveSource.Prover.experiment
#check OwfCommit.CircuitAdaptiveSource.argument
#print axioms OwfCommit.CircuitAdaptiveSource.argument
#check OwfCommit.CircuitAdaptiveGraph.Prover.dimension
#print axioms OwfCommit.CircuitAdaptiveGraph.Prover.dimension
#check OwfCommit.CircuitAdaptiveGraph.Prover.experiment
#print axioms OwfCommit.CircuitAdaptiveGraph.Prover.experiment
#check OwfCommit.CircuitAdaptiveGraph.Prover.supported
#print axioms OwfCommit.CircuitAdaptiveGraph.Prover.supported
#check OwfCommit.CircuitAdaptiveGraph.Prover.efficient
#print axioms OwfCommit.CircuitAdaptiveGraph.Prover.efficient
#check OwfCommit.CircuitAdaptiveGraph.Prover.worst_case
#print axioms OwfCommit.CircuitAdaptiveGraph.Prover.worst_case
#check OwfCommit.CircuitAdaptiveGraph.Prover.result
#print axioms OwfCommit.CircuitAdaptiveGraph.Prover.result
#check OwfCommit.CircuitAdaptiveGraph.install
#print axioms OwfCommit.CircuitAdaptiveGraph.install
#check OwfCommit.CircuitAdaptiveGraph.paths_eq
#print axioms OwfCommit.CircuitAdaptiveGraph.paths_eq
#check OwfCommit.CircuitAdaptiveGraph.argument
#print axioms OwfCommit.CircuitAdaptiveGraph.argument
#check OwfCommit.AdaptiveSender.Family.printed
#print axioms OwfCommit.AdaptiveSender.Family.printed
#check OwfCommit.AdaptiveSender.Family.Installed.same
#print axioms OwfCommit.AdaptiveSender.Family.Installed.same
#check OwfCommit.AdaptiveSender.Family.total
#print axioms OwfCommit.AdaptiveSender.Family.total
#check OwfCommit.AdaptiveSender.discard_joint
#print axioms OwfCommit.AdaptiveSender.discard_joint
#check OwfCommit.AdaptiveSender.binary_joint
#print axioms OwfCommit.AdaptiveSender.binary_joint
#check OwfCommit.AdaptiveSender.compile
#print axioms OwfCommit.AdaptiveSender.compile
#check OwfCommit.AdaptiveSender.secure
#print axioms OwfCommit.AdaptiveSender.secure
#check OwfCommit.AdaptiveSender.binding
#print axioms OwfCommit.AdaptiveSender.binding
#check OwfCommit.UniformCircuitSecurity.adaptive
#print axioms OwfCommit.UniformCircuitSecurity.adaptive
#check OwfCommit.UniformCircuitSecurity.of_flagged
#print axioms OwfCommit.UniformCircuitSecurity.of_flagged
#check OwfCommit.UniformCircuitSecurity.of_printers
#print axioms OwfCommit.UniformCircuitSecurity.of_printers
#check OwfCommit.TranscriptBridge.Terminal.adaptive_channel
#print axioms OwfCommit.TranscriptBridge.Terminal.adaptive_channel
#check OwfCommit.TranscriptBridge.Terminal.adaptive_full
#print axioms OwfCommit.TranscriptBridge.Terminal.adaptive_full
#check OwfCommit.TranscriptBridge.Terminal.adaptive_replay
#print axioms OwfCommit.TranscriptBridge.Terminal.adaptive_replay
#check OwfCommit.TranscriptBridge.Terminal.adaptive
#print axioms OwfCommit.TranscriptBridge.Terminal.adaptive
#check OwfCommit.TranscriptBridge.Terminal.exists_common_writer_and_reader
#print axioms OwfCommit.TranscriptBridge.Terminal.exists_common_writer_and_reader
#check OwfCommit.TranscriptBridge.Terminal.Joint.fixed
#print axioms OwfCommit.TranscriptBridge.Terminal.Joint.fixed
#check OwfCommit.TranscriptBridge.Terminal.direct
#print axioms OwfCommit.TranscriptBridge.Terminal.direct
#check OwfCommit.TranscriptBridge.Terminal.Writer.step_final
#print axioms OwfCommit.TranscriptBridge.Terminal.Writer.step_final
#check OwfCommit.TranscriptBridge.Terminal.Complete.toFull
#print axioms OwfCommit.TranscriptBridge.Terminal.Complete.toFull
#check OwfCommit.TranscriptBridge.Terminal.public_schedule
#print axioms OwfCommit.TranscriptBridge.Terminal.public_schedule

-- Temporary quantum storage and efficient transcript simulation.
#print OwfCommit.FreshAncilla.Family
#print OwfCommit.FreshAncilla.action
#print OwfCommit.FreshAncilla.slice
#print OwfCommit.FreshAncilla.Generated
#print OwfCommit.FreshAncilla.ImplementsOn
#print OwfCommit.FreshAncilla.Realizes
#print OwfCommit.FreshAncilla.Security
#print OwfCommit.FreshAncilla.Coin.oldDevices
#print OwfCommit.FreshAncilla.Coin.boundedDevices
#print OwfCommit.FreshAncilla.Argument
#print OwfCommit.FreshAncilla.Family.Cost
#print OwfCommit.CircuitFreshParticipant.Family
#print OwfCommit.CircuitFreshParticipant.Physical
#print OwfCommit.CircuitFreshSource.Source
#print OwfCommit.CircuitFreshSource.Source.FalseOnly
#print OwfCommit.CircuitFreshGraph.Prover
#print OwfCommit.CircuitFreshGraph.Prover.Efficient
#print OwfCommit.CircuitReadout.Efficient
#print OwfCommit.CircuitReadout.Fields
#print OwfCommit.TranscriptCircuit.Subject
#print OwfCommit.TranscriptCircuit.Recorder
#print OwfCommit.TranscriptCircuit.Captures
#print OwfCommit.TranscriptCircuit.Simulator
#print OwfCommit.TranscriptCircuit.Simulator.Accurate
#print OwfCommit.TranscriptCircuit.Simulator.Secure
#print OwfCommit.TranscriptCircuit.Complete
#print OwfCommit.TranscriptSecurity.Argument
#print OwfCommit.TranscriptSecurity.Result
#check OwfCommit.FreshAncilla.complete
#print axioms OwfCommit.FreshAncilla.complete
#check OwfCommit.FreshAncilla.deferred
#print axioms OwfCommit.FreshAncilla.deferred
#check OwfCommit.FreshAncilla.generated_iff
#print axioms OwfCommit.FreshAncilla.generated_iff
#check OwfCommit.FreshAncilla.compile_uniform
#print axioms OwfCommit.FreshAncilla.compile_uniform
#check OwfCommit.FreshAncilla.Simple.uniform_iff
#print axioms OwfCommit.FreshAncilla.Simple.uniform_iff
#check OwfCommit.FreshAncilla.Simple.compile_logged
#print axioms OwfCommit.FreshAncilla.Simple.compile_logged
#check OwfCommit.FreshAncilla.outcome_law
#print axioms OwfCommit.FreshAncilla.outcome_law
#check OwfCommit.FreshAncilla.outcome_support_iff
#print axioms OwfCommit.FreshAncilla.outcome_support_iff
#check OwfCommit.FreshAncilla.posterior
#print axioms OwfCommit.FreshAncilla.posterior
#check OwfCommit.FreshAncilla.port_run
#print axioms OwfCommit.FreshAncilla.port_run
#check OwfCommit.FreshAncilla.port_selected
#print axioms OwfCommit.FreshAncilla.port_selected
#check OwfCommit.FreshAncilla.act_selected
#print axioms OwfCommit.FreshAncilla.act_selected
#check OwfCommit.FreshAncilla.Family.target_matches
#print axioms OwfCommit.FreshAncilla.Family.target_matches
#check OwfCommit.FreshAncilla.Family.readout_kraus
#print axioms OwfCommit.FreshAncilla.Family.readout_kraus
#check OwfCommit.FreshAncilla.Family.all_sequences
#print axioms OwfCommit.FreshAncilla.Family.all_sequences
#check OwfCommit.FreshAncilla.Family.compiled_paths
#print axioms OwfCommit.FreshAncilla.Family.compiled_paths
#check OwfCommit.FreshAncilla.Family.worst_case
#print axioms OwfCommit.FreshAncilla.Family.worst_case
#check OwfCommit.FreshAncilla.Family.source_and_target
#print axioms OwfCommit.FreshAncilla.Family.source_and_target
#check OwfCommit.FreshAncilla.exists_zero_iff
#print axioms OwfCommit.FreshAncilla.exists_zero_iff
#check OwfCommit.FreshAncilla.zero_matches
#print axioms OwfCommit.FreshAncilla.zero_matches
#check OwfCommit.FreshAncilla.Coin.implemented_fair
#print axioms OwfCommit.FreshAncilla.Coin.implemented_fair
#check OwfCommit.FreshAncilla.Coin.zero_devices
#print axioms OwfCommit.FreshAncilla.Coin.zero_devices
#check OwfCommit.FreshAncilla.Coin.strict_one
#print axioms OwfCommit.FreshAncilla.Coin.strict_one
#check OwfCommit.FreshAncilla.Coin.strict_devices
#print axioms OwfCommit.FreshAncilla.Coin.strict_devices
#check OwfCommit.FreshAncilla.Coin.strict_family
#print axioms OwfCommit.FreshAncilla.Coin.strict_family
#check OwfCommit.FreshAncilla.ofGuarded_matches
#print axioms OwfCommit.FreshAncilla.ofGuarded_matches
#check OwfCommit.FreshAncilla.backward
#print axioms OwfCommit.FreshAncilla.backward
#check OwfCommit.FreshAncilla.correspondence
#print axioms OwfCommit.FreshAncilla.correspondence
#check OwfCommit.FreshAncilla.forward
#print axioms OwfCommit.FreshAncilla.forward
#check OwfCommit.FreshAncilla.reverse
#print axioms OwfCommit.FreshAncilla.reverse
#check OwfCommit.FreshAncilla.Realizes.repeated
#print axioms OwfCommit.FreshAncilla.Realizes.repeated
#check OwfCommit.FreshAncilla.Realizes.compiled
#print axioms OwfCommit.FreshAncilla.Realizes.compiled
#check OwfCommit.FreshAncilla.Realizes.views_eq
#print axioms OwfCommit.FreshAncilla.Realizes.views_eq
#check OwfCommit.FreshAncilla.Realizes.log
#print axioms OwfCommit.FreshAncilla.Realizes.log
#check OwfCommit.FreshAncilla.Realizes.joint
#print axioms OwfCommit.FreshAncilla.Realizes.joint
#check OwfCommit.FreshAncilla.Realizes.full_readout
#print axioms OwfCommit.FreshAncilla.Realizes.full_readout
#check OwfCommit.FreshAncilla.Realizes.full_event
#print axioms OwfCommit.FreshAncilla.Realizes.full_event
#check OwfCommit.FreshAncilla.transfer
#print axioms OwfCommit.FreshAncilla.transfer
#check OwfCommit.FreshAncilla.logged
#print axioms OwfCommit.FreshAncilla.logged
#check OwfCommit.FreshAncilla.scheduled
#print axioms OwfCommit.FreshAncilla.scheduled
#check OwfCommit.FreshAncilla.buffers
#print axioms OwfCommit.FreshAncilla.buffers
#check OwfCommit.FreshAncilla.argument
#print axioms OwfCommit.FreshAncilla.argument
#check OwfCommit.CircuitFreshParticipant.compile
#print axioms OwfCommit.CircuitFreshParticipant.compile
#check OwfCommit.CircuitFreshParticipant.binding
#print axioms OwfCommit.CircuitFreshParticipant.binding
#check OwfCommit.CircuitFreshParticipant.Family.total
#print axioms OwfCommit.CircuitFreshParticipant.Family.total
#check OwfCommit.CircuitFreshParticipant.Family.Installed.same
#print axioms OwfCommit.CircuitFreshParticipant.Family.Installed.same
#check OwfCommit.CircuitFreshParticipant.physical
#print axioms OwfCommit.CircuitFreshParticipant.physical
#check OwfCommit.CircuitFreshParticipant.secure
#print axioms OwfCommit.CircuitFreshParticipant.secure
#check OwfCommit.CircuitFreshSender.deferral
#print axioms OwfCommit.CircuitFreshSender.deferral
#check OwfCommit.CircuitFreshSender.binary_measured
#print axioms OwfCommit.CircuitFreshSender.binary_measured
#check OwfCommit.CircuitFreshSender.Coin.one_work_needed
#print axioms OwfCommit.CircuitFreshSender.Coin.one_work_needed
#check OwfCommit.CircuitFreshSource.Source.cost
#print axioms OwfCommit.CircuitFreshSource.Source.cost
#check OwfCommit.CircuitFreshSource.Source.Installed.false_iff
#print axioms OwfCommit.CircuitFreshSource.Source.Installed.false_iff
#check OwfCommit.CircuitFreshSource.Source.Installed.joint_eq
#print axioms OwfCommit.CircuitFreshSource.Source.Installed.joint_eq
#check OwfCommit.CircuitFreshSource.Prover.sample
#print axioms OwfCommit.CircuitFreshSource.Prover.sample
#check OwfCommit.CircuitFreshSource.Prover.supported
#print axioms OwfCommit.CircuitFreshSource.Prover.supported
#check OwfCommit.CircuitFreshSource.Prover.experiment
#print axioms OwfCommit.CircuitFreshSource.Prover.experiment
#check OwfCommit.CircuitFreshSource.Prover.physical
#print axioms OwfCommit.CircuitFreshSource.Prover.physical
#check OwfCommit.CircuitFreshGraph.Prover.supported
#print axioms OwfCommit.CircuitFreshGraph.Prover.supported
#check OwfCommit.CircuitFreshGraph.Prover.history_eq
#print axioms OwfCommit.CircuitFreshGraph.Prover.history_eq
#check OwfCommit.CircuitFreshGraph.Prover.target_selection
#print axioms OwfCommit.CircuitFreshGraph.Prover.target_selection
#check OwfCommit.CircuitFreshGraph.Prover.experiment
#print axioms OwfCommit.CircuitFreshGraph.Prover.experiment
#check OwfCommit.CircuitFreshGraph.Prover.program
#print axioms OwfCommit.CircuitFreshGraph.Prover.program
#check OwfCommit.CircuitFreshGraph.Prover.efficient
#print axioms OwfCommit.CircuitFreshGraph.Prover.efficient
#check OwfCommit.CircuitFreshGraph.Prover.prefix_target
#print axioms OwfCommit.CircuitFreshGraph.Prover.prefix_target
#check OwfCommit.CircuitFreshGraph.Prover.prefix_charged
#print axioms OwfCommit.CircuitFreshGraph.Prover.prefix_charged
#check OwfCommit.CircuitFreshGraph.Prover.prefix_bound
#print axioms OwfCommit.CircuitFreshGraph.Prover.prefix_bound
#check OwfCommit.FreshAncilla.graph_security
#print axioms OwfCommit.FreshAncilla.graph_security
#check OwfCommit.FreshAncilla.source_security
#print axioms OwfCommit.FreshAncilla.source_security
#check OwfCommit.CircuitReadout.compile
#print axioms OwfCommit.CircuitReadout.compile
#check OwfCommit.CircuitReadout.joint
#print axioms OwfCommit.CircuitReadout.joint
#check OwfCommit.CircuitReadout.efficient
#print axioms OwfCommit.CircuitReadout.efficient
#check OwfCommit.CircuitReadout.device
#print axioms OwfCommit.CircuitReadout.device
#check OwfCommit.CircuitReadout.original
#print axioms OwfCommit.CircuitReadout.original
#check OwfCommit.CircuitReadout.fresh
#print axioms OwfCommit.CircuitReadout.fresh
#check OwfCommit.TranscriptCircuit.smallSize_largeSize
#print axioms OwfCommit.TranscriptCircuit.smallSize_largeSize
#check OwfCommit.TranscriptCircuit.restore_query_general
#print axioms OwfCommit.TranscriptCircuit.restore_query_general
#check OwfCommit.TranscriptCircuit.mask_iff
#print axioms OwfCommit.TranscriptCircuit.mask_iff
#check OwfCommit.TranscriptCircuit.SlotsDecoder.build
#print axioms OwfCommit.TranscriptCircuit.SlotsDecoder.build
#check OwfCommit.TranscriptCircuit.install_device
#print axioms OwfCommit.TranscriptCircuit.install_device
#check OwfCommit.TranscriptCircuit.allocation_exists
#print axioms OwfCommit.TranscriptCircuit.allocation_exists
#check OwfCommit.TranscriptCircuit.SlotsDecoder.read_eq
#print axioms OwfCommit.TranscriptCircuit.SlotsDecoder.read_eq
#check OwfCommit.TranscriptCircuit.SlotsDecoder.budget
#print axioms OwfCommit.TranscriptCircuit.SlotsDecoder.budget
#check OwfCommit.TranscriptCircuit.captures
#print axioms OwfCommit.TranscriptCircuit.captures
#check OwfCommit.TranscriptCircuit.graph_certified
#print axioms OwfCommit.TranscriptCircuit.graph_certified
#check OwfCommit.TranscriptCircuit.graph_secure
#print axioms OwfCommit.TranscriptCircuit.graph_secure
#check OwfCommit.TranscriptCircuit.Replay.recorded
#print axioms OwfCommit.TranscriptCircuit.Replay.recorded
#check OwfCommit.TranscriptCircuit.Recorder.event
#print axioms OwfCommit.TranscriptCircuit.Recorder.event
#check OwfCommit.TranscriptCircuit.Recorder.simulated
#print axioms OwfCommit.TranscriptCircuit.Recorder.simulated
#check OwfCommit.TranscriptCircuit.Recorder.failure
#print axioms OwfCommit.TranscriptCircuit.Recorder.failure
#check OwfCommit.TranscriptCircuit.Recorder.decoded_full
#print axioms OwfCommit.TranscriptCircuit.Recorder.decoded_full
#check OwfCommit.TranscriptCircuit.Recorder.decoded_online
#print axioms OwfCommit.TranscriptCircuit.Recorder.decoded_online
#check OwfCommit.TranscriptCircuit.Recorder.decoded_le
#print axioms OwfCommit.TranscriptCircuit.Recorder.decoded_le
#check OwfCommit.TranscriptCircuit.Simulator.polynomial
#print axioms OwfCommit.TranscriptCircuit.Simulator.polynomial
#check OwfCommit.TranscriptCircuit.Simulator.secure
#print axioms OwfCommit.TranscriptCircuit.Simulator.secure
#check OwfCommit.TranscriptCircuit.Simulator.accurate
#print axioms OwfCommit.TranscriptCircuit.Simulator.accurate
#check OwfCommit.TranscriptCircuit.complete
#print axioms OwfCommit.TranscriptCircuit.complete
#check OwfCommit.TranscriptCircuit.exists_transcript_simulator
#print axioms OwfCommit.TranscriptCircuit.exists_transcript_simulator
#check OwfCommit.TranscriptCircuit.one_reader
#print axioms OwfCommit.TranscriptCircuit.one_reader
#check OwfCommit.TranscriptSecurity.argument_iff
#print axioms OwfCommit.TranscriptSecurity.argument_iff
#check OwfCommit.TranscriptSecurity.extend
#print axioms OwfCommit.TranscriptSecurity.extend
#check OwfCommit.TranscriptSecurity.original
#print axioms OwfCommit.TranscriptSecurity.original
#check OwfCommit.TranscriptSecurity.from_np
#print axioms OwfCommit.TranscriptSecurity.from_np
#check OwfCommit.TranscriptSecurity.security_with_transcripts
#print axioms OwfCommit.TranscriptSecurity.security_with_transcripts
#check OwfCommit.TranscriptSecurity.common_transcript_decoder
#print axioms OwfCommit.TranscriptSecurity.common_transcript_decoder
#check OwfCommit.TranscriptSecurity.of_printers
#print axioms OwfCommit.TranscriptSecurity.of_printers
#check OwfCommit.TranscriptSecurity.of_existence
#print axioms OwfCommit.TranscriptSecurity.of_existence
#check OwfCommit.FreshAncilla.Simple.attaches_calls
#print axioms OwfCommit.FreshAncilla.Simple.attaches_calls
#check OwfCommit.FreshAncilla.Simple.attaches
#print axioms OwfCommit.FreshAncilla.Simple.attaches
#check OwfCommit.FreshAncilla.Simple.logged_branch
#print axioms OwfCommit.FreshAncilla.Simple.logged_branch

-- Public inputs, checked tapes and finite-dimensional transcript simulation.
#print OwfCommit.CircuitConsequences.Result
#print OwfCommit.FlaggedInverter.Printed.law
#print OwfCommit.FlaggedInverter.Printed.checked
#print OwfCommit.FlaggedInverter.Printed.Expresses
#print OwfCommit.FlaggedInverter.Printed.Hard
#print OwfCommit.FlaggedInverter.Printed.ordinary
#print OwfCommit.PrivateDimension.sample
#print OwfCommit.PrivateDimension.bypass
#print OwfCommit.PrivateDimension.Selector
#print OwfCommit.PrivateDimension.selection
#print OwfCommit.PrivateDimension.plan
#print OwfCommit.PrivateDimension.Accurate
#print OwfCommit.PrivateDimension.Secure
#print OwfCommit.PrivateDimension.Reads
#print OwfCommit.PrivateDimension.Complete
#print OwfCommit.LengthBatch.restrictTest
#print OwfCommit.LengthPositive.positive
#print OwfCommit.LengthPositive.delta
#print OwfCommit.LengthArm.arm
#print OwfCommit.LengthReflect.Implementation
#print OwfCommit.LengthAverage.mean
#print OwfCommit.LengthPool.loss
#print OwfCommit.LengthCircuit.Complete
#print OwfCommit.PublicLength.law
#print OwfCommit.PublicLength.Binding
#print OwfCommit.PublicLength.Circuit.law
#print OwfCommit.PublicLength.Circuit.Binding
#print OwfCommit.PublicLength.Circuit.prefixGap
#print OwfCommit.PublicLength.Circuit.Simultaneous
#print OwfCommit.PublicLength.Circuit.Covers
#print OwfCommit.PublicLength.Circuit.Complete
#check OwfCommit.CircuitConsequences.security_with_transcripts_and_lengths
#print axioms OwfCommit.CircuitConsequences.security_with_transcripts_and_lengths
#check OwfCommit.CircuitConsequences.common_selector_and_decoder
#print axioms OwfCommit.CircuitConsequences.common_selector_and_decoder
#check OwfCommit.CircuitConsequences.of_recorded_security
#print axioms OwfCommit.CircuitConsequences.of_recorded_security
#check OwfCommit.CircuitConsequences.security_for_public_length
#print axioms OwfCommit.CircuitConsequences.security_for_public_length
#check OwfCommit.CircuitConsequences.of_candidate_printers
#print axioms OwfCommit.CircuitConsequences.of_candidate_printers
#check OwfCommit.CircuitConsequences.of_flagged
#print axioms OwfCommit.CircuitConsequences.of_flagged
#check OwfCommit.CircuitConsequences.of_existence
#print axioms OwfCommit.CircuitConsequences.of_existence
#check OwfCommit.CircuitConsequences.evaluation_iff_machine
#print axioms OwfCommit.CircuitConsequences.evaluation_iff_machine
#check OwfCommit.CircuitConsequences.owf_iff_machine
#print axioms OwfCommit.CircuitConsequences.owf_iff_machine
#check OwfCommit.CircuitConsequences.owf_iff_flagged_printers
#print axioms OwfCommit.CircuitConsequences.owf_iff_flagged_printers
#check OwfCommit.CircuitConsequences.machine_security_of_circuit_owf
#print axioms OwfCommit.CircuitConsequences.machine_security_of_circuit_owf
#check OwfCommit.CircuitConsequences.of_machine
#print axioms OwfCommit.CircuitConsequences.of_machine
#check OwfCommit.CircuitConsequences.of_flagged_printers
#print axioms OwfCommit.CircuitConsequences.of_flagged_printers
#check OwfCommit.FlaggedInverter.Printed.invalid
#print axioms OwfCommit.FlaggedInverter.Printed.invalid
#check OwfCommit.FlaggedInverter.Printed.serialized
#print axioms OwfCommit.FlaggedInverter.Printed.serialized
#check OwfCommit.FlaggedInverter.Printed.parsed
#print axioms OwfCommit.FlaggedInverter.Printed.parsed
#check OwfCommit.FlaggedInverter.Printed.abort
#print axioms OwfCommit.FlaggedInverter.Printed.abort
#check OwfCommit.FlaggedInverter.Printed.generated
#print axioms OwfCommit.FlaggedInverter.Printed.generated
#check OwfCommit.FlaggedInverter.Printed.same
#print axioms OwfCommit.FlaggedInverter.Printed.same
#check OwfCommit.FlaggedInverter.Printed.complete
#print axioms OwfCommit.FlaggedInverter.Printed.complete
#check OwfCommit.FlaggedInverter.Printed.flagged_iff
#print axioms OwfCommit.FlaggedInverter.Printed.flagged_iff
#check OwfCommit.FlaggedInverter.Printed.exact_law
#print axioms OwfCommit.FlaggedInverter.Printed.exact_law
#check OwfCommit.FlaggedInverter.Printed.adaptive
#print axioms OwfCommit.FlaggedInverter.Printed.adaptive
#check OwfCommit.FlaggedInverter.Printed.hard_iff
#print axioms OwfCommit.FlaggedInverter.Printed.hard_iff
#check OwfCommit.FlaggedInverter.Printed.exact_iff
#print axioms OwfCommit.FlaggedInverter.Printed.exact_iff
#check OwfCommit.FlaggedInverter.Printed.branch
#print axioms OwfCommit.FlaggedInverter.Printed.branch
#check OwfCommit.FlaggedInverter.Printed.success_flag
#print axioms OwfCommit.FlaggedInverter.Printed.success_flag
#check OwfCommit.FlaggedInverter.Printed.ordinary_score
#print axioms OwfCommit.FlaggedInverter.Printed.ordinary_score
#check OwfCommit.FlaggedInverter.Printed.ordinary_implemented
#print axioms OwfCommit.FlaggedInverter.Printed.ordinary_implemented
#check OwfCommit.FlaggedInverter.Printed.machine
#print axioms OwfCommit.FlaggedInverter.Printed.machine
#check OwfCommit.PrivateDimension.all_stop_iff
#print axioms OwfCommit.PrivateDimension.all_stop_iff
#check OwfCommit.PrivateDimension.all_native_idle_iff
#print axioms OwfCommit.PrivateDimension.all_native_idle_iff
#check OwfCommit.PrivateDimension.inactiveVerifier_stops
#print axioms OwfCommit.PrivateDimension.inactiveVerifier_stops
#check OwfCommit.PrivateDimension.unsupported
#print axioms OwfCommit.PrivateDimension.unsupported
#check OwfCommit.PrivateDimension.repeated
#print axioms OwfCommit.PrivateDimension.repeated
#check OwfCommit.PrivateDimension.factor
#print axioms OwfCommit.PrivateDimension.factor
#check OwfCommit.PrivateDimension.product
#print axioms OwfCommit.PrivateDimension.product
#check OwfCommit.PrivateDimension.forget_idle
#print axioms OwfCommit.PrivateDimension.forget_idle
#check OwfCommit.PrivateDimension.bypass_sample
#print axioms OwfCommit.PrivateDimension.bypass_sample
#check OwfCommit.PrivateDimension.bypass_discard_operator
#print axioms OwfCommit.PrivateDimension.bypass_discard_operator
#check OwfCommit.PrivateDimension.bypass_exact
#print axioms OwfCommit.PrivateDimension.bypass_exact
#check OwfCommit.PrivateDimension.reindex_inverse
#print axioms OwfCommit.PrivateDimension.reindex_inverse
#check OwfCommit.PrivateDimension.reindex_discard
#print axioms OwfCommit.PrivateDimension.reindex_discard
#check OwfCommit.PrivateDimension.reindex_relabel
#print axioms OwfCommit.PrivateDimension.reindex_relabel
#check OwfCommit.PrivateDimension.source
#print axioms OwfCommit.PrivateDimension.source
#check OwfCommit.PrivateDimension.source_joint
#print axioms OwfCommit.PrivateDimension.source_joint
#check OwfCommit.PrivateDimension.readout
#print axioms OwfCommit.PrivateDimension.readout
#check OwfCommit.PrivateDimension.statistic
#print axioms OwfCommit.PrivateDimension.statistic
#check OwfCommit.PrivateDimension.no_width_only
#print axioms OwfCommit.PrivateDimension.no_width_only
#check OwfCommit.PrivateDimension.selection_power
#print axioms OwfCommit.PrivateDimension.selection_power
#check OwfCommit.PrivateDimension.has_selector
#print axioms OwfCommit.PrivateDimension.has_selector
#check OwfCommit.PrivateDimension.Selector.implementation
#print axioms OwfCommit.PrivateDimension.Selector.implementation
#check OwfCommit.PrivateDimension.Selector.cost
#print axioms OwfCommit.PrivateDimension.Selector.cost
#check OwfCommit.PrivateDimension.Selector.total
#print axioms OwfCommit.PrivateDimension.Selector.total
#check OwfCommit.PrivateDimension.polynomial
#print axioms OwfCommit.PrivateDimension.polynomial
#check OwfCommit.PrivateDimension.direct_accurate
#print axioms OwfCommit.PrivateDimension.direct_accurate
#check OwfCommit.PrivateDimension.silent_accurate
#print axioms OwfCommit.PrivateDimension.silent_accurate
#check OwfCommit.PrivateDimension.secure
#print axioms OwfCommit.PrivateDimension.secure
#check OwfCommit.PrivateDimension.Accurate.decoded
#print axioms OwfCommit.PrivateDimension.Accurate.decoded
#check OwfCommit.PrivateDimension.Accurate.online
#print axioms OwfCommit.PrivateDimension.Accurate.online
#check OwfCommit.PrivateDimension.Accurate.full
#print axioms OwfCommit.PrivateDimension.Accurate.full
#check OwfCommit.PrivateDimension.Accurate.post
#print axioms OwfCommit.PrivateDimension.Accurate.post
#check OwfCommit.PrivateDimension.Accurate.replay
#print axioms OwfCommit.PrivateDimension.Accurate.replay
#check OwfCommit.PrivateDimension.Accurate.label
#print axioms OwfCommit.PrivateDimension.Accurate.label
#check OwfCommit.PrivateDimension.Accurate.event
#print axioms OwfCommit.PrivateDimension.Accurate.event
#check OwfCommit.PrivateDimension.Accurate.marginal
#print axioms OwfCommit.PrivateDimension.Accurate.marginal
#check OwfCommit.PrivateDimension.generated
#print axioms OwfCommit.PrivateDimension.generated
#check OwfCommit.PrivateDimension.charged
#print axioms OwfCommit.PrivateDimension.charged
#check OwfCommit.PrivateDimension.reads
#print axioms OwfCommit.PrivateDimension.reads
#check OwfCommit.PrivateDimension.complete
#print axioms OwfCommit.PrivateDimension.complete
#check OwfCommit.PrivateDimension.complete_iff
#print axioms OwfCommit.PrivateDimension.complete_iff
#check OwfCommit.LengthBatch.batch_resize
#print axioms OwfCommit.LengthBatch.batch_resize
#check OwfCommit.LengthBatch.batch_lengths
#print axioms OwfCommit.LengthBatch.batch_lengths
#check OwfCommit.LengthBatch.splice
#print axioms OwfCommit.LengthBatch.splice
#check OwfCommit.LengthBatch.opening
#print axioms OwfCommit.LengthBatch.opening
#check OwfCommit.LengthBatch.opening_registers
#print axioms OwfCommit.LengthBatch.opening_registers
#check OwfCommit.LengthBatch.original_gap
#print axioms OwfCommit.LengthBatch.original_gap
#check OwfCommit.LengthTail.choose_surjective
#print axioms OwfCommit.LengthTail.choose_surjective
#check OwfCommit.LengthTail.tail_run
#print axioms OwfCommit.LengthTail.tail_run
#check OwfCommit.LengthTail.write_end
#print axioms OwfCommit.LengthTail.write_end
#check OwfCommit.LengthRail.run_gap_insert
#print axioms OwfCommit.LengthRail.run_gap_insert
#check OwfCommit.LengthRail.score_difference
#print axioms OwfCommit.LengthRail.score_difference
#check OwfCommit.LengthPositive.positive_nonneg
#print axioms OwfCommit.LengthPositive.positive_nonneg
#check OwfCommit.LengthPositive.hybrid_square
#print axioms OwfCommit.LengthPositive.hybrid_square
#check OwfCommit.LengthPositive.test_square
#print axioms OwfCommit.LengthPositive.test_square
#check OwfCommit.LengthPositive.gap_square
#print axioms OwfCommit.LengthPositive.gap_square
#check OwfCommit.LengthReflect.reflection_square
#print axioms OwfCommit.LengthReflect.reflection_square
#check OwfCommit.LengthReflect.generated
#print axioms OwfCommit.LengthReflect.generated
#check OwfCommit.LengthReflect.Implementation.clean_joint
#print axioms OwfCommit.LengthReflect.Implementation.clean_joint
#check OwfCommit.LengthReflect.Implementation.twice_joint
#print axioms OwfCommit.LengthReflect.Implementation.twice_joint
#check OwfCommit.LengthReflect.Implementation.polynomial
#print axioms OwfCommit.LengthReflect.Implementation.polynomial
#check OwfCommit.LengthArm.generated
#print axioms OwfCommit.LengthArm.generated
#check OwfCommit.LengthArm.gap
#print axioms OwfCommit.LengthArm.gap
#check OwfCommit.LengthSession.compile
#print axioms OwfCommit.LengthSession.compile
#check OwfCommit.LengthSession.positions_run
#print axioms OwfCommit.LengthSession.positions_run
#check OwfCommit.LengthSession.compiled_score
#print axioms OwfCommit.LengthSession.compiled_score
#check OwfCommit.LengthSession.compiled_gap
#print axioms OwfCommit.LengthSession.compiled_gap
#check OwfCommit.LengthAverage.bound
#print axioms OwfCommit.LengthAverage.bound
#check OwfCommit.LengthAverage.mean_nonneg
#print axioms OwfCommit.LengthAverage.mean_nonneg
#check OwfCommit.LengthAverage.square
#print axioms OwfCommit.LengthAverage.square
#check OwfCommit.LengthAverage.negligible
#print axioms OwfCommit.LengthAverage.negligible
#check OwfCommit.LengthPool.exists_bit_sender_with_pooled_gap
#print axioms OwfCommit.LengthPool.exists_bit_sender_with_pooled_gap
#check OwfCommit.LengthPool.gap_sq_le_pooled_gap
#print axioms OwfCommit.LengthPool.gap_sq_le_pooled_gap
#check OwfCommit.LengthPool.exists_bit_sender_for_all_lengths
#print axioms OwfCommit.LengthPool.exists_bit_sender_for_all_lengths
#check OwfCommit.LengthPool.exists_generated_upper_bound
#print axioms OwfCommit.LengthPool.exists_generated_upper_bound
#check OwfCommit.LengthPool.binding
#print axioms OwfCommit.LengthPool.binding
#check OwfCommit.LengthPool.simultaneous
#print axioms OwfCommit.LengthPool.simultaneous
#check OwfCommit.LengthPool.negligible_mean_square
#print axioms OwfCommit.LengthPool.negligible_mean_square
#check OwfCommit.LengthCircuit.exists_bit_device_for_scheduled_length
#print axioms OwfCommit.LengthCircuit.exists_bit_device_for_scheduled_length
#check OwfCommit.LengthCircuit.binding
#print axioms OwfCommit.LengthCircuit.binding
#check OwfCommit.LengthCircuit.security_for_external_lengths
#print axioms OwfCommit.LengthCircuit.security_for_external_lengths
#check OwfCommit.PublicLength.boot_compile
#print axioms OwfCommit.PublicLength.boot_compile
#check OwfCommit.PublicLength.boot_run
#print axioms OwfCommit.PublicLength.boot_run
#check OwfCommit.PublicLength.positions_run
#print axioms OwfCommit.PublicLength.positions_run
#check OwfCommit.PublicLength.batch_split
#print axioms OwfCommit.PublicLength.batch_split
#check OwfCommit.PublicLength.compiled_gap
#print axioms OwfCommit.PublicLength.compiled_gap
#check OwfCommit.PublicLength.widen_batch
#print axioms OwfCommit.PublicLength.widen_batch
#check OwfCommit.PublicLength.widen_uniform
#print axioms OwfCommit.PublicLength.widen_uniform
#check OwfCommit.PublicLength.widen_input
#print axioms OwfCommit.PublicLength.widen_input
#check OwfCommit.PublicLength.pooled
#print axioms OwfCommit.PublicLength.pooled
#check OwfCommit.PublicLength.negligible
#print axioms OwfCommit.PublicLength.negligible
#check OwfCommit.PublicLength.gap_sq_le_sum_scores
#print axioms OwfCommit.PublicLength.gap_sq_le_sum_scores
#check OwfCommit.PublicLength.exists_bit_sender_with_pooled_gap
#print axioms OwfCommit.PublicLength.exists_bit_sender_with_pooled_gap
#check OwfCommit.PublicLength.gap_sq_le_pooled_gap
#print axioms OwfCommit.PublicLength.gap_sq_le_pooled_gap
#check OwfCommit.PublicLength.exists_bit_sender_for_all_inputs
#print axioms OwfCommit.PublicLength.exists_bit_sender_for_all_inputs
#check OwfCommit.PublicLength.binding
#print axioms OwfCommit.PublicLength.binding
#check OwfCommit.PublicLength.binding_with_public_length
#print axioms OwfCommit.PublicLength.binding_with_public_length
#check OwfCommit.PublicLength.Circuit.compile_preserves_law_and_gap
#print axioms OwfCommit.PublicLength.Circuit.compile_preserves_law_and_gap
#check OwfCommit.PublicLength.Circuit.binding_iff
#print axioms OwfCommit.PublicLength.Circuit.binding_iff
#check OwfCommit.PublicLength.Circuit.exists_bit_device_for_all_inputs
#print axioms OwfCommit.PublicLength.Circuit.exists_bit_device_for_all_inputs
#check OwfCommit.PublicLength.Circuit.binding
#print axioms OwfCommit.PublicLength.Circuit.binding
#check OwfCommit.PublicLength.Circuit.public_length
#print axioms OwfCommit.PublicLength.Circuit.public_length
#check OwfCommit.PublicLength.Circuit.exists_uniform_gap_bound
#print axioms OwfCommit.PublicLength.Circuit.exists_uniform_gap_bound
#check OwfCommit.PublicLength.Circuit.reserve_law
#print axioms OwfCommit.PublicLength.Circuit.reserve_law
#check OwfCommit.PublicLength.Circuit.covers
#print axioms OwfCommit.PublicLength.Circuit.covers
#check OwfCommit.PublicLength.Circuit.exists_generated_capacity
#print axioms OwfCommit.PublicLength.Circuit.exists_generated_capacity
#check OwfCommit.PublicLength.Circuit.prefix_continuation_eq
#print axioms OwfCommit.PublicLength.Circuit.prefix_continuation_eq
#check OwfCommit.PublicLength.Circuit.prefixGap_full_length
#print axioms OwfCommit.PublicLength.Circuit.prefixGap_full_length
#check OwfCommit.PublicLength.Circuit.prefix_eq
#print axioms OwfCommit.PublicLength.Circuit.prefix_eq
#check OwfCommit.PublicLength.Circuit.simultaneous
#print axioms OwfCommit.PublicLength.Circuit.simultaneous
#check OwfCommit.PublicLength.Circuit.Simultaneous.mean_abs_gap_le
#print axioms OwfCommit.PublicLength.Circuit.Simultaneous.mean_abs_gap_le
#check OwfCommit.PublicLength.Circuit.eligible_of_prefix_support
#print axioms OwfCommit.PublicLength.Circuit.eligible_of_prefix_support
#check OwfCommit.PublicLength.Circuit.security_with_public_input
#print axioms OwfCommit.PublicLength.Circuit.security_with_public_input

-- Basis-input circuits, native games and complete log simulation.
#check OwfCommit.PrintedCircuit.Block.all_steps
#print axioms OwfCommit.PrintedCircuit.Block.all_steps
#check OwfCommit.PrintedCircuit.Block.exact
#print axioms OwfCommit.PrintedCircuit.Block.exact
#check OwfCommit.PrintedCircuit.Block.uniform
#print axioms OwfCommit.PrintedCircuit.Block.uniform
#check OwfCommit.PrintedCircuit.Control.bounds
#print axioms OwfCommit.PrintedCircuit.Control.bounds
#check OwfCommit.PrintedCircuit.Control.polynomial
#print axioms OwfCommit.PrintedCircuit.Control.polynomial
#check OwfCommit.PrintedCircuit.Implements.joint
#print axioms OwfCommit.PrintedCircuit.Implements.joint
#check OwfCommit.PrintedCircuit.Reader.access
#print axioms OwfCommit.PrintedCircuit.Reader.access
#check OwfCommit.PrintedCircuit.Reader.native
#print axioms OwfCommit.PrintedCircuit.Reader.native
#check OwfCommit.PrintedCircuit.Request.budget
#print axioms OwfCommit.PrintedCircuit.Request.budget
#check OwfCommit.PrintedCircuit.Request.decoded
#print axioms OwfCommit.PrintedCircuit.Request.decoded
#check OwfCommit.PrintedCircuit.Static.Family.panel
#print axioms OwfCommit.PrintedCircuit.Static.Family.panel
#check OwfCommit.PrintedCircuit.Static.Family.run_K
#print axioms OwfCommit.PrintedCircuit.Static.Family.run_K
#check OwfCommit.PrintedCircuit.Static.Implements.native
#print axioms OwfCommit.PrintedCircuit.Static.Implements.native
#check OwfCommit.PrintedCircuit.Static.Initial.false_iff
#print axioms OwfCommit.PrintedCircuit.Static.Initial.false_iff
#check OwfCommit.PrintedCircuit.Static.Initial.retained
#print axioms OwfCommit.PrintedCircuit.Static.Initial.retained
#check OwfCommit.PrintedCircuit.Static.Initial.support
#print axioms OwfCommit.PrintedCircuit.Static.Initial.support
#check OwfCommit.PrintedCircuit.Static.Initial.weight
#print axioms OwfCommit.PrintedCircuit.Static.Initial.weight
#check OwfCommit.PrintedCircuit.Static.Initial.zero
#print axioms OwfCommit.PrintedCircuit.Static.Initial.zero
#check OwfCommit.PrintedCircuit.Static.Machine.clock
#print axioms OwfCommit.PrintedCircuit.Static.Machine.clock
#check OwfCommit.PrintedCircuit.Static.Machine.timetable
#print axioms OwfCommit.PrintedCircuit.Static.Machine.timetable
#check OwfCommit.PrintedCircuit.Static.Origin.false_iff
#print axioms OwfCommit.PrintedCircuit.Static.Origin.false_iff
#check OwfCommit.PrintedCircuit.Static.Origin.generate_eq
#print axioms OwfCommit.PrintedCircuit.Static.Origin.generate_eq
#check OwfCommit.PrintedCircuit.Static.Origin.joint
#print axioms OwfCommit.PrintedCircuit.Static.Origin.joint
#check OwfCommit.PrintedCircuit.Static.Origin.retained
#print axioms OwfCommit.PrintedCircuit.Static.Origin.retained
#check OwfCommit.PrintedCircuit.Static.Origin.sample_eq
#print axioms OwfCommit.PrintedCircuit.Static.Origin.sample_eq
#check OwfCommit.PrintedCircuit.Static.Origin.weight
#print axioms OwfCommit.PrintedCircuit.Static.Origin.weight
#check OwfCommit.PrintedCircuit.Static.Panel.bounds
#print axioms OwfCommit.PrintedCircuit.Static.Panel.bounds
#check OwfCommit.PrintedCircuit.Static.Panel.header
#print axioms OwfCommit.PrintedCircuit.Static.Panel.header
#check OwfCommit.PrintedCircuit.Static.Panel.polynomial
#print axioms OwfCommit.PrintedCircuit.Static.Panel.polynomial
#check OwfCommit.PrintedCircuit.Static.Panel.same
#print axioms OwfCommit.PrintedCircuit.Static.Panel.same
#check OwfCommit.PrintedCircuit.Static.Prover.charged
#print axioms OwfCommit.PrintedCircuit.Static.Prover.charged
#check OwfCommit.PrintedCircuit.Static.Prover.cost
#print axioms OwfCommit.PrintedCircuit.Static.Prover.cost
#check OwfCommit.PrintedCircuit.Static.Prover.experiment
#print axioms OwfCommit.PrintedCircuit.Static.Prover.experiment
#check OwfCommit.PrintedCircuit.Static.Prover.history_eq
#print axioms OwfCommit.PrintedCircuit.Static.Prover.history_eq
#check OwfCommit.PrintedCircuit.Static.Prover.memory_eq
#print axioms OwfCommit.PrintedCircuit.Static.Prover.memory_eq
#check OwfCommit.PrintedCircuit.Static.Prover.program
#print axioms OwfCommit.PrintedCircuit.Static.Prover.program
#check OwfCommit.PrintedCircuit.Static.Prover.strategy_eq
#print axioms OwfCommit.PrintedCircuit.Static.Prover.strategy_eq
#check OwfCommit.PrintedCircuit.Static.Prover.supported
#print axioms OwfCommit.PrintedCircuit.Static.Prover.supported
#check OwfCommit.PrintedCircuit.Static.Prover.worst
#print axioms OwfCommit.PrintedCircuit.Static.Prover.worst
#check OwfCommit.PrintedCircuit.Static.Reverse.joint
#print axioms OwfCommit.PrintedCircuit.Static.Reverse.joint
#check OwfCommit.PrintedCircuit.Static.Sender.binding
#print axioms OwfCommit.PrintedCircuit.Static.Sender.binding
#check OwfCommit.PrintedCircuit.Static.Sender.complete
#print axioms OwfCommit.PrintedCircuit.Static.Sender.complete
#check OwfCommit.PrintedCircuit.Static.Sender.cost
#print axioms OwfCommit.PrintedCircuit.Static.Sender.cost
#check OwfCommit.PrintedCircuit.Static.Sender.game_eq
#print axioms OwfCommit.PrintedCircuit.Static.Sender.game_eq
#check OwfCommit.PrintedCircuit.Static.Sender.row_eq
#print axioms OwfCommit.PrintedCircuit.Static.Sender.row_eq
#check OwfCommit.PrintedCircuit.Static.Sender.secure
#print axioms OwfCommit.PrintedCircuit.Static.Sender.secure
#check OwfCommit.PrintedCircuit.Static.Sender.session
#print axioms OwfCommit.PrintedCircuit.Static.Sender.session
#check OwfCommit.PrintedCircuit.Static.Sender.stopped
#print axioms OwfCommit.PrintedCircuit.Static.Sender.stopped
#check OwfCommit.PrintedCircuit.Static.Verifier.act_eq
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.act_eq
#check OwfCommit.PrintedCircuit.Static.Verifier.attempts
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.attempts
#check OwfCommit.PrintedCircuit.Static.Verifier.cost
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.cost
#check OwfCommit.PrintedCircuit.Static.Verifier.install
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.install
#check OwfCommit.PrintedCircuit.Static.Verifier.port_eq
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.port_eq
#check OwfCommit.PrintedCircuit.Static.Verifier.simulated
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.simulated
#check OwfCommit.PrintedCircuit.Static.Verifier.simulator
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.simulator
#check OwfCommit.PrintedCircuit.Static.Verifier.track
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.track
#check OwfCommit.PrintedCircuit.Static.actual_eq
#print axioms OwfCommit.PrintedCircuit.Static.actual_eq
#check OwfCommit.PrintedCircuit.Static.board_uniform
#print axioms OwfCommit.PrintedCircuit.Static.board_uniform
#check OwfCommit.PrintedCircuit.Static.build
#print axioms OwfCommit.PrintedCircuit.Static.build
#check OwfCommit.PrintedCircuit.Static.capture_eq
#print axioms OwfCommit.PrintedCircuit.Static.capture_eq
#check OwfCommit.PrintedCircuit.Static.close
#print axioms OwfCommit.PrintedCircuit.Static.close
#check OwfCommit.PrintedCircuit.Static.columns
#print axioms OwfCommit.PrintedCircuit.Static.columns
#check OwfCommit.PrintedCircuit.Static.compile
#print axioms OwfCommit.PrintedCircuit.Static.compile
#check OwfCommit.PrintedCircuit.Static.dynamic_iff_by_length
#print axioms OwfCommit.PrintedCircuit.Static.dynamic_iff_by_length
#check OwfCommit.PrintedCircuit.Static.hardware
#print axioms OwfCommit.PrintedCircuit.Static.hardware
#check OwfCommit.PrintedCircuit.Static.joint
#print axioms OwfCommit.PrintedCircuit.Static.joint
#check OwfCommit.PrintedCircuit.Static.measured_eq
#print axioms OwfCommit.PrintedCircuit.Static.measured_eq
#check OwfCommit.PrintedCircuit.Static.monitored
#print axioms OwfCommit.PrintedCircuit.Static.monitored
#check OwfCommit.PrintedCircuit.Static.participant
#print axioms OwfCommit.PrintedCircuit.Static.participant
#check OwfCommit.PrintedCircuit.Static.realize
#print axioms OwfCommit.PrintedCircuit.Static.realize
#check OwfCommit.PrintedCircuit.Static.reify
#print axioms OwfCommit.PrintedCircuit.Static.reify
#check OwfCommit.PrintedCircuit.Static.repeated
#print axioms OwfCommit.PrintedCircuit.Static.repeated
#check OwfCommit.PrintedCircuit.Static.reverse
#print axioms OwfCommit.PrintedCircuit.Static.reverse
#check OwfCommit.PrintedCircuit.Static.reverse_K
#print axioms OwfCommit.PrintedCircuit.Static.reverse_K
#check OwfCommit.PrintedCircuit.Static.secure_with
#print axioms OwfCommit.PrintedCircuit.Static.secure_with
#check OwfCommit.PrintedCircuit.Static.security
#print axioms OwfCommit.PrintedCircuit.Static.security
#check OwfCommit.PrintedCircuit.Static.source
#print axioms OwfCommit.PrintedCircuit.Static.source
#check OwfCommit.PrintedCircuit.Static.verifier
#print axioms OwfCommit.PrintedCircuit.Static.verifier
#check OwfCommit.PrintedCircuit.Static.watched
#print axioms OwfCommit.PrintedCircuit.Static.watched
#check OwfCommit.PrintedCircuit.accurate
#print axioms OwfCommit.PrintedCircuit.accurate
#check OwfCommit.PrintedCircuit.clean_result
#print axioms OwfCommit.PrintedCircuit.clean_result
#check OwfCommit.PrintedCircuit.compile
#print axioms OwfCommit.PrintedCircuit.compile
#check OwfCommit.PrintedCircuit.complete
#print axioms OwfCommit.PrintedCircuit.complete
#check OwfCommit.PrintedCircuit.control
#print axioms OwfCommit.PrintedCircuit.control
#check OwfCommit.PrintedCircuit.describe
#print axioms OwfCommit.PrintedCircuit.describe
#check OwfCommit.PrintedCircuit.emits
#print axioms OwfCommit.PrintedCircuit.emits
#check OwfCommit.PrintedCircuit.flat_eq
#print axioms OwfCommit.PrintedCircuit.flat_eq
#check OwfCommit.PrintedCircuit.graphTable
#print axioms OwfCommit.PrintedCircuit.graphTable
#check OwfCommit.PrintedCircuit.implements
#print axioms OwfCommit.PrintedCircuit.implements
#check OwfCommit.PrintedCircuit.joint
#print axioms OwfCommit.PrintedCircuit.joint
#check OwfCommit.PrintedCircuit.observed
#print axioms OwfCommit.PrintedCircuit.observed
#check OwfCommit.PrintedCircuit.printed
#print axioms OwfCommit.PrintedCircuit.printed
#check OwfCommit.PrintedCircuit.result_valid
#print axioms OwfCommit.PrintedCircuit.result_valid
#check OwfCommit.PrintedCircuit.returned
#print axioms OwfCommit.PrintedCircuit.returned
#check OwfCommit.PrintedCircuit.secure_iff
#print axioms OwfCommit.PrintedCircuit.secure_iff
#check OwfCommit.PrintedCircuit.sequence
#print axioms OwfCommit.PrintedCircuit.sequence
#check OwfCommit.PrintedCircuit.single_writer
#print axioms OwfCommit.PrintedCircuit.single_writer
#check OwfCommit.PrintedCircuit.source_writer
#print axioms OwfCommit.PrintedCircuit.source_writer
#check OwfCommit.PrintedCircuit.timed
#print axioms OwfCommit.PrintedCircuit.timed
#check OwfCommit.PrintedCircuit.uniform_graph
#print axioms OwfCommit.PrintedCircuit.uniform_graph
#check OwfCommit.PrintedCircuit.whole
#print axioms OwfCommit.PrintedCircuit.whole
#check OwfCommit.CircuitTheorems.argument_of_adaptive_security
#print axioms OwfCommit.CircuitTheorems.argument_of_adaptive_security
#check OwfCommit.CircuitTheorems.uniform_decoder_for_all_relations
#print axioms OwfCommit.CircuitTheorems.uniform_decoder_for_all_relations
#check OwfCommit.CircuitTheorems.argument_of_np
#print axioms OwfCommit.CircuitTheorems.argument_of_np
#check OwfCommit.CircuitTheorems.commitments_and_zk
#print axioms OwfCommit.CircuitTheorems.commitments_and_zk
#check OwfCommit.CircuitTheorems.of_machine_one_wayness
#print axioms OwfCommit.CircuitTheorems.of_machine_one_wayness
#check OwfCommit.CircuitTheorems.of_flagged_printers
#print axioms OwfCommit.CircuitTheorems.of_flagged_printers
#check OwfCommit.CircuitTheorems.of_printed_security
#print axioms OwfCommit.CircuitTheorems.of_printed_security
#check OwfCommit.PrintedCircuitSecurity.uniform_circuit_translations
#print axioms OwfCommit.PrintedCircuitSecurity.uniform_circuit_translations
#check OwfCommit.PrintedCircuitSecurity.common_transcript_decoder
#print axioms OwfCommit.PrintedCircuitSecurity.common_transcript_decoder
#check OwfCommit.PrintedCircuitSecurity.arguments_with_printed_simulator
#print axioms OwfCommit.PrintedCircuitSecurity.arguments_with_printed_simulator
#check OwfCommit.PrintedCircuitSecurity.security_by_input_length
#print axioms OwfCommit.PrintedCircuitSecurity.security_by_input_length
#check OwfCommit.PrintedCircuitSecurity.of_machine
#print axioms OwfCommit.PrintedCircuitSecurity.of_machine
#check OwfCommit.PrintedCircuitSecurity.of_flagged_printers
#print axioms OwfCommit.PrintedCircuitSecurity.of_flagged_printers
#check OwfCommit.PrintedCircuitSecurity.of_transcript_and_length_security
#print axioms OwfCommit.PrintedCircuitSecurity.of_transcript_and_length_security

-- Framed requests and agreement on the full physical measurement.
#check OwfCommit.PrintedCircuit.Static.Clean.branch
#print axioms OwfCommit.PrintedCircuit.Static.Clean.branch
#check OwfCommit.PrintedCircuit.Static.Clean.correspond
#print axioms OwfCommit.PrintedCircuit.Static.Clean.correspond
#check OwfCommit.PrintedCircuit.Static.Clean.lifted
#print axioms OwfCommit.PrintedCircuit.Static.Clean.lifted
#check OwfCommit.PrintedCircuit.Static.Clean.raw
#print axioms OwfCommit.PrintedCircuit.Static.Clean.raw
#check OwfCommit.PrintedCircuit.Static.Clean.zero
#print axioms OwfCommit.PrintedCircuit.Static.Clean.zero
#check OwfCommit.PrintedCircuit.Static.Copy.Matches.false_iff
#print axioms OwfCommit.PrintedCircuit.Static.Copy.Matches.false_iff
#check OwfCommit.PrintedCircuit.Static.Copy.Matches.initial
#print axioms OwfCommit.PrintedCircuit.Static.Copy.Matches.initial
#check OwfCommit.PrintedCircuit.Static.Copy.Matches.joint
#print axioms OwfCommit.PrintedCircuit.Static.Copy.Matches.joint
#check OwfCommit.PrintedCircuit.Static.Copy.Matches.law
#print axioms OwfCommit.PrintedCircuit.Static.Copy.Matches.law
#check OwfCommit.PrintedCircuit.Static.Copy.Matches.posterior
#print axioms OwfCommit.PrintedCircuit.Static.Copy.Matches.posterior
#check OwfCommit.PrintedCircuit.Static.Copy.Matches.push
#print axioms OwfCommit.PrintedCircuit.Static.Copy.Matches.push
#check OwfCommit.PrintedCircuit.Static.Copy.Matches.retained
#print axioms OwfCommit.PrintedCircuit.Static.Copy.Matches.retained
#check OwfCommit.PrintedCircuit.Static.Copy.Matches.support
#print axioms OwfCommit.PrintedCircuit.Static.Copy.Matches.support
#check OwfCommit.PrintedCircuit.Static.Copy.Matches.weight
#print axioms OwfCommit.PrintedCircuit.Static.Copy.Matches.weight
#check OwfCommit.PrintedCircuit.Static.Copy.Matches.zero
#print axioms OwfCommit.PrintedCircuit.Static.Copy.Matches.zero
#check OwfCommit.PrintedCircuit.Static.Copy.compile
#print axioms OwfCommit.PrintedCircuit.Static.Copy.compile
#check OwfCommit.PrintedCircuit.Static.Copy.faithful
#print axioms OwfCommit.PrintedCircuit.Static.Copy.faithful
#check OwfCommit.PrintedCircuit.Static.Dialogue.adaptive_iff
#print axioms OwfCommit.PrintedCircuit.Static.Dialogue.adaptive_iff
#check OwfCommit.PrintedCircuit.Static.Dialogue.backward
#print axioms OwfCommit.PrintedCircuit.Static.Dialogue.backward
#check OwfCommit.PrintedCircuit.Static.Dialogue.exact_iff
#print axioms OwfCommit.PrintedCircuit.Static.Dialogue.exact_iff
#check OwfCommit.PrintedCircuit.Static.Dialogue.forward
#print axioms OwfCommit.PrintedCircuit.Static.Dialogue.forward
#check OwfCommit.PrintedCircuit.Static.Dialogue.framed_iff
#print axioms OwfCommit.PrintedCircuit.Static.Dialogue.framed_iff
#check OwfCommit.PrintedCircuit.Static.Dialogue.from_stack
#print axioms OwfCommit.PrintedCircuit.Static.Dialogue.from_stack
#check OwfCommit.PrintedCircuit.Static.Dialogue.stack_iff_framed_circuit
#print axioms OwfCommit.PrintedCircuit.Static.Dialogue.stack_iff_framed_circuit
#check OwfCommit.PrintedCircuit.Static.Dialogue.verifier_query_iff
#print axioms OwfCommit.PrintedCircuit.Static.Dialogue.verifier_query_iff
#check OwfCommit.PrintedCircuit.Static.Dialogue.source_request_iff
#print axioms OwfCommit.PrintedCircuit.Static.Dialogue.source_request_iff
#check OwfCommit.PrintedCircuit.Static.Dialogue.stack_iff
#print axioms OwfCommit.PrintedCircuit.Static.Dialogue.stack_iff
#check OwfCommit.PrintedCircuit.Static.Dialogue.to_stack
#print axioms OwfCommit.PrintedCircuit.Static.Dialogue.to_stack
#check OwfCommit.PrintedCircuit.Static.Family.K_rows
#print axioms OwfCommit.PrintedCircuit.Static.Family.K_rows
#check OwfCommit.PrintedCircuit.Static.Family.bits_rows
#print axioms OwfCommit.PrintedCircuit.Static.Family.bits_rows
#check OwfCommit.PrintedCircuit.Static.Family.observe_bits
#print axioms OwfCommit.PrintedCircuit.Static.Family.observe_bits
#check OwfCommit.PrintedCircuit.Static.Family.observe_lift
#print axioms OwfCommit.PrintedCircuit.Static.Family.observe_lift
#check OwfCommit.PrintedCircuit.Static.Family.port_rows
#print axioms OwfCommit.PrintedCircuit.Static.Family.port_rows
#check OwfCommit.PrintedCircuit.Static.Family.reduced
#print axioms OwfCommit.PrintedCircuit.Static.Family.reduced
#check OwfCommit.PrintedCircuit.Static.Family.rows_input
#print axioms OwfCommit.PrintedCircuit.Static.Family.rows_input
#check OwfCommit.PrintedCircuit.Static.Family.rows_val
#print axioms OwfCommit.PrintedCircuit.Static.Family.rows_val
#check OwfCommit.PrintedCircuit.Static.Family.width
#print axioms OwfCommit.PrintedCircuit.Static.Family.width
#check OwfCommit.PrintedCircuit.Static.Form.clock_le
#print axioms OwfCommit.PrintedCircuit.Static.Form.clock_le
#check OwfCommit.PrintedCircuit.Static.Form.fits
#print axioms OwfCommit.PrintedCircuit.Static.Form.fits
#check OwfCommit.PrintedCircuit.Static.Form.recode
#print axioms OwfCommit.PrintedCircuit.Static.Form.recode
#check OwfCommit.PrintedCircuit.Static.Form.width
#print axioms OwfCommit.PrintedCircuit.Static.Form.width
#check OwfCommit.PrintedCircuit.Static.Form.writes
#print axioms OwfCommit.PrintedCircuit.Static.Form.writes
#check OwfCommit.PrintedCircuit.Static.Framed.observer
#print axioms OwfCommit.PrintedCircuit.Static.Framed.observer
#check OwfCommit.PrintedCircuit.Static.Framed.print
#print axioms OwfCommit.PrintedCircuit.Static.Framed.print
#check OwfCommit.PrintedCircuit.Static.Parsed.prepare
#print axioms OwfCommit.PrintedCircuit.Static.Parsed.prepare
#check OwfCommit.PrintedCircuit.Static.Parsed.suffix
#print axioms OwfCommit.PrintedCircuit.Static.Parsed.suffix
#check OwfCommit.PrintedCircuit.Static.Recode.adaptive
#print axioms OwfCommit.PrintedCircuit.Static.Recode.adaptive
#check OwfCommit.PrintedCircuit.Static.Recode.generated
#print axioms OwfCommit.PrintedCircuit.Static.Recode.generated
#check OwfCommit.PrintedCircuit.Static.Recode.run
#print axioms OwfCommit.PrintedCircuit.Static.Recode.run
#check OwfCommit.PrintedCircuit.Static.Verifier.Implements.actual_eq
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.Implements.actual_eq
#check OwfCommit.PrintedCircuit.Static.Verifier.Implements.matching
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.Implements.matching
#check OwfCommit.PrintedCircuit.Static.Verifier.Implements.monitor
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.Implements.monitor
#check OwfCommit.PrintedCircuit.Static.Verifier.Implements.rounds
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.Implements.rounds
#check OwfCommit.PrintedCircuit.Static.Verifier.active_eq
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.active_eq
#check OwfCommit.PrintedCircuit.Static.Verifier.common_iff
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.common_iff
#check OwfCommit.PrintedCircuit.Static.Verifier.framed_of_program
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.framed_of_program
#check OwfCommit.PrintedCircuit.Static.Verifier.reserve_mono
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.reserve_mono
#check OwfCommit.PrintedCircuit.Static.Verifier.reserve_poly
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.reserve_poly
#check OwfCommit.PrintedCircuit.Static.Verifier.setup_le
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.setup_le
#check OwfCommit.PrintedCircuit.Static.Verifier.time_poly
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.time_poly
#check OwfCommit.PrintedCircuit.Static.Verifier.to_program
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.to_program
#check OwfCommit.PrintedCircuit.Static.appended_fit
#print axioms OwfCommit.PrintedCircuit.Static.appended_fit
#check OwfCommit.PrintedCircuit.Static.appended_frame
#print axioms OwfCommit.PrintedCircuit.Static.appended_frame
#check OwfCommit.PrintedCircuit.Static.exact_interactive_simulation
#print axioms OwfCommit.PrintedCircuit.Static.exact_interactive_simulation
#check OwfCommit.PrintedCircuit.Static.clean
#print axioms OwfCommit.PrintedCircuit.Static.clean
#check OwfCommit.PrintedCircuit.Static.discard_headers
#print axioms OwfCommit.PrintedCircuit.Static.discard_headers
#check OwfCommit.PrintedCircuit.Static.forget
#print axioms OwfCommit.PrintedCircuit.Static.forget
#check OwfCommit.PrintedCircuit.Static.framed
#print axioms OwfCommit.PrintedCircuit.Static.framed
#check OwfCommit.PrintedCircuit.Static.from_length
#print axioms OwfCommit.PrintedCircuit.Static.from_length
#check OwfCommit.PrintedCircuit.Static.grouping
#print axioms OwfCommit.PrintedCircuit.Static.grouping
#check OwfCommit.PrintedCircuit.Static.observation_size
#print axioms OwfCommit.PrintedCircuit.Static.observation_size
#check OwfCommit.PrintedCircuit.Static.padded_K
#print axioms OwfCommit.PrintedCircuit.Static.padded_K
#check OwfCommit.PrintedCircuit.Static.parsed_frame
#print axioms OwfCommit.PrintedCircuit.Static.parsed_frame
#check OwfCommit.PrintedCircuit.Static.parsed_query
#print axioms OwfCommit.PrintedCircuit.Static.parsed_query
#check OwfCommit.PrintedCircuit.Static.parsed_source
#print axioms OwfCommit.PrintedCircuit.Static.parsed_source
#check OwfCommit.PrintedCircuit.Static.raw_slice
#print axioms OwfCommit.PrintedCircuit.Static.raw_slice
#check OwfCommit.PrintedCircuit.Static.slot_eq
#print axioms OwfCommit.PrintedCircuit.Static.slot_eq
#check OwfCommit.PrintedCircuit.Static.source_framed
#print axioms OwfCommit.PrintedCircuit.Static.source_framed
#check OwfCommit.CircuitTheorems.Argument.guarded_verifier
#print axioms OwfCommit.CircuitTheorems.Argument.guarded_verifier

/- Per-size circuits, complete source laws and unguarded verifier sessions. -/
#check OwfCommit.PrintedCircuit.Static.Advance
#print axioms OwfCommit.PrintedCircuit.Static.Advance
#check OwfCommit.PrintedCircuit.Static.Advance.same
#print axioms OwfCommit.PrintedCircuit.Static.Advance.same
#check OwfCommit.PrintedCircuit.Static.Before
#print axioms OwfCommit.PrintedCircuit.Static.Before
#check OwfCommit.PrintedCircuit.Static.Boot.Outcome
#print axioms OwfCommit.PrintedCircuit.Static.Boot.Outcome
#check OwfCommit.PrintedCircuit.Static.Boot.branch
#print axioms OwfCommit.PrintedCircuit.Static.Boot.branch
#check OwfCommit.PrintedCircuit.Static.Boot.call
#print axioms OwfCommit.PrintedCircuit.Static.Boot.call
#check OwfCommit.PrintedCircuit.Static.Boot.data
#print axioms OwfCommit.PrintedCircuit.Static.Boot.data
#check OwfCommit.PrintedCircuit.Static.Boot.false_iff
#print axioms OwfCommit.PrintedCircuit.Static.Boot.false_iff
#check OwfCommit.PrintedCircuit.Static.Boot.gates
#print axioms OwfCommit.PrintedCircuit.Static.Boot.gates
#check OwfCommit.PrintedCircuit.Static.Boot.has_word
#print axioms OwfCommit.PrintedCircuit.Static.Boot.has_word
#check OwfCommit.PrintedCircuit.Static.Boot.index
#print axioms OwfCommit.PrintedCircuit.Static.Boot.index
#check OwfCommit.PrintedCircuit.Static.Boot.joint
#print axioms OwfCommit.PrintedCircuit.Static.Boot.joint
#check OwfCommit.PrintedCircuit.Static.Boot.label
#print axioms OwfCommit.PrintedCircuit.Static.Boot.label
#check OwfCommit.PrintedCircuit.Static.Boot.mass
#print axioms OwfCommit.PrintedCircuit.Static.Boot.mass
#check OwfCommit.PrintedCircuit.Static.Boot.observer
#print axioms OwfCommit.PrintedCircuit.Static.Boot.observer
#check OwfCommit.PrintedCircuit.Static.Boot.posterior
#print axioms OwfCommit.PrintedCircuit.Static.Boot.posterior
#check OwfCommit.PrintedCircuit.Static.Boot.push
#print axioms OwfCommit.PrintedCircuit.Static.Boot.push
#check OwfCommit.PrintedCircuit.Static.Boot.raw
#print axioms OwfCommit.PrintedCircuit.Static.Boot.raw
#check OwfCommit.PrintedCircuit.Static.Boot.read
#print axioms OwfCommit.PrintedCircuit.Static.Boot.read
#check OwfCommit.PrintedCircuit.Static.Boot.source
#print axioms OwfCommit.PrintedCircuit.Static.Boot.source
#check OwfCommit.PrintedCircuit.Static.Boot.space
#print axioms OwfCommit.PrintedCircuit.Static.Boot.space
#check OwfCommit.PrintedCircuit.Static.Boot.start
#print axioms OwfCommit.PrintedCircuit.Static.Boot.start
#check OwfCommit.PrintedCircuit.Static.Boot.start_eq
#print axioms OwfCommit.PrintedCircuit.Static.Boot.start_eq
#check OwfCommit.PrintedCircuit.Static.Boot.uniform
#print axioms OwfCommit.PrintedCircuit.Static.Boot.uniform
#check OwfCommit.PrintedCircuit.Static.Boot.width
#print axioms OwfCommit.PrintedCircuit.Static.Boot.width
#check OwfCommit.PrintedCircuit.Static.Boot.work
#print axioms OwfCommit.PrintedCircuit.Static.Boot.work
#check OwfCommit.PrintedCircuit.Static.Boot.work_size
#print axioms OwfCommit.PrintedCircuit.Static.Boot.work_size
#check OwfCommit.PrintedCircuit.Static.Dialogue.sized_iff
#print axioms OwfCommit.PrintedCircuit.Static.Dialogue.sized_iff
#check OwfCommit.PrintedCircuit.Static.Form.by_size
#print axioms OwfCommit.PrintedCircuit.Static.Form.by_size
#check OwfCommit.PrintedCircuit.Static.Form.padded_le
#print axioms OwfCommit.PrintedCircuit.Static.Form.padded_le
#check OwfCommit.PrintedCircuit.Static.Form.room
#print axioms OwfCommit.PrintedCircuit.Static.Form.room
#check OwfCommit.PrintedCircuit.Static.Marker.column
#print axioms OwfCommit.PrintedCircuit.Static.Marker.column
#check OwfCommit.PrintedCircuit.Static.Marker.column_index
#print axioms OwfCommit.PrintedCircuit.Static.Marker.column_index
#check OwfCommit.PrintedCircuit.Static.Marker.flag
#print axioms OwfCommit.PrintedCircuit.Static.Marker.flag
#check OwfCommit.PrintedCircuit.Static.Marker.gate_count
#print axioms OwfCommit.PrintedCircuit.Static.Marker.gate_count
#check OwfCommit.PrintedCircuit.Static.Marker.index
#print axioms OwfCommit.PrintedCircuit.Static.Marker.index
#check OwfCommit.PrintedCircuit.Static.Marker.outside
#print axioms OwfCommit.PrintedCircuit.Static.Marker.outside
#check OwfCommit.PrintedCircuit.Static.Marker.outside_range
#print axioms OwfCommit.PrintedCircuit.Static.Marker.outside_range
#check OwfCommit.PrintedCircuit.Static.Marker.prefixed
#print axioms OwfCommit.PrintedCircuit.Static.Marker.prefixed
#check OwfCommit.PrintedCircuit.Static.Marker.route
#print axioms OwfCommit.PrintedCircuit.Static.Marker.route
#check OwfCommit.PrintedCircuit.Static.Marker.tagged
#print axioms OwfCommit.PrintedCircuit.Static.Marker.tagged
#check OwfCommit.PrintedCircuit.Static.Marker.uniform
#print axioms OwfCommit.PrintedCircuit.Static.Marker.uniform
#check OwfCommit.PrintedCircuit.Static.Origin.Cost
#print axioms OwfCommit.PrintedCircuit.Static.Origin.Cost
#check OwfCommit.PrintedCircuit.Static.Origin.Samples
#print axioms OwfCommit.PrintedCircuit.Static.Origin.Samples
#check OwfCommit.PrintedCircuit.Static.Origin.boot_match
#print axioms OwfCommit.PrintedCircuit.Static.Origin.boot_match
#check OwfCommit.PrintedCircuit.Static.Origin.cost
#print axioms OwfCommit.PrintedCircuit.Static.Origin.cost
#check OwfCommit.PrintedCircuit.Static.Origin.experiment
#print axioms OwfCommit.PrintedCircuit.Static.Origin.experiment
#check OwfCommit.PrintedCircuit.Static.Origin.experiment_eq
#print axioms OwfCommit.PrintedCircuit.Static.Origin.experiment_eq
#check OwfCommit.PrintedCircuit.Static.Origin.experiments_iff
#print axioms OwfCommit.PrintedCircuit.Static.Origin.experiments_iff
#check OwfCommit.PrintedCircuit.Static.Origin.false_samples_iff
#print axioms OwfCommit.PrintedCircuit.Static.Origin.false_samples_iff
#check OwfCommit.PrintedCircuit.Static.Origin.finite
#print axioms OwfCommit.PrintedCircuit.Static.Origin.finite
#check OwfCommit.PrintedCircuit.Static.Origin.finite_iff
#print axioms OwfCommit.PrintedCircuit.Static.Origin.finite_iff
#check OwfCommit.PrintedCircuit.Static.Origin.firstCost
#print axioms OwfCommit.PrintedCircuit.Static.Origin.firstCost
#check OwfCommit.PrintedCircuit.Static.Origin.from_finite
#print axioms OwfCommit.PrintedCircuit.Static.Origin.from_finite
#check OwfCommit.PrintedCircuit.Static.Origin.physical
#print axioms OwfCommit.PrintedCircuit.Static.Origin.physical
#check OwfCommit.PrintedCircuit.Static.Origin.promise
#print axioms OwfCommit.PrintedCircuit.Static.Origin.promise
#check OwfCommit.PrintedCircuit.Static.Origin.ready
#print axioms OwfCommit.PrintedCircuit.Static.Origin.ready
#check OwfCommit.PrintedCircuit.Static.Origin.samples
#print axioms OwfCommit.PrintedCircuit.Static.Origin.samples
#check OwfCommit.PrintedCircuit.Static.Origin.seedChannel
#print axioms OwfCommit.PrintedCircuit.Static.Origin.seedChannel
#check OwfCommit.PrintedCircuit.Static.Origin.seedChannel_eq
#print axioms OwfCommit.PrintedCircuit.Static.Origin.seedChannel_eq
#check OwfCommit.PrintedCircuit.Static.Origin.seed_row
#print axioms OwfCommit.PrintedCircuit.Static.Origin.seed_row
#check OwfCommit.PrintedCircuit.Static.Origin.state
#print axioms OwfCommit.PrintedCircuit.Static.Origin.state
#check OwfCommit.PrintedCircuit.Static.Origin.state_boot
#print axioms OwfCommit.PrintedCircuit.Static.Origin.state_boot
#check OwfCommit.PrintedCircuit.Static.Origin.state_eq
#print axioms OwfCommit.PrintedCircuit.Static.Origin.state_eq
#check OwfCommit.PrintedCircuit.Static.Origin.support_iff
#print axioms OwfCommit.PrintedCircuit.Static.Origin.support_iff
#check OwfCommit.PrintedCircuit.Static.Origin.to_finite
#print axioms OwfCommit.PrintedCircuit.Static.Origin.to_finite
#check OwfCommit.PrintedCircuit.Static.Origin.total
#print axioms OwfCommit.PrintedCircuit.Static.Origin.total
#check OwfCommit.PrintedCircuit.Static.Packet.discard_eq
#print axioms OwfCommit.PrintedCircuit.Static.Packet.discard_eq
#check OwfCommit.PrintedCircuit.Static.Packet.discard_joint
#print axioms OwfCommit.PrintedCircuit.Static.Packet.discard_joint
#check OwfCommit.PrintedCircuit.Static.Packet.discard_kraus
#print axioms OwfCommit.PrintedCircuit.Static.Packet.discard_kraus
#check OwfCommit.PrintedCircuit.Static.Packet.equivalent
#print axioms OwfCommit.PrintedCircuit.Static.Packet.equivalent
#check OwfCommit.PrintedCircuit.Static.Packet.follow_eq
#print axioms OwfCommit.PrintedCircuit.Static.Packet.follow_eq
#check OwfCommit.PrintedCircuit.Static.Packet.initial_eq
#print axioms OwfCommit.PrintedCircuit.Static.Packet.initial_eq
#check OwfCommit.PrintedCircuit.Static.Packet.measure_eq
#print axioms OwfCommit.PrintedCircuit.Static.Packet.measure_eq
#check OwfCommit.PrintedCircuit.Static.Packet.outcome_bits
#print axioms OwfCommit.PrintedCircuit.Static.Packet.outcome_bits
#check OwfCommit.PrintedCircuit.Static.Packet.outcome_branch
#print axioms OwfCommit.PrintedCircuit.Static.Packet.outcome_branch
#check OwfCommit.PrintedCircuit.Static.Packet.outcome_joint
#print axioms OwfCommit.PrintedCircuit.Static.Packet.outcome_joint
#check OwfCommit.PrintedCircuit.Static.Packet.outcome_posterior
#print axioms OwfCommit.PrintedCircuit.Static.Packet.outcome_posterior
#check OwfCommit.PrintedCircuit.Static.Packet.outcome_report
#print axioms OwfCommit.PrintedCircuit.Static.Packet.outcome_report
#check OwfCommit.PrintedCircuit.Static.Packet.select_eq
#print axioms OwfCommit.PrintedCircuit.Static.Packet.select_eq
#check OwfCommit.PrintedCircuit.Static.Packet.selected
#print axioms OwfCommit.PrintedCircuit.Static.Packet.selected
#check OwfCommit.PrintedCircuit.Static.Packet.test_eq
#print axioms OwfCommit.PrintedCircuit.Static.Packet.test_eq
#check OwfCommit.PrintedCircuit.Static.Packet.test_joint
#print axioms OwfCommit.PrintedCircuit.Static.Packet.test_joint
#check OwfCommit.PrintedCircuit.Static.Packet.test_kraus
#print axioms OwfCommit.PrintedCircuit.Static.Packet.test_kraus
#check OwfCommit.PrintedCircuit.Static.Parsed.change
#print axioms OwfCommit.PrintedCircuit.Static.Parsed.change
#check OwfCommit.PrintedCircuit.Static.Prepared
#print axioms OwfCommit.PrintedCircuit.Static.Prepared
#check OwfCommit.PrintedCircuit.Static.Prepared.experiment
#print axioms OwfCommit.PrintedCircuit.Static.Prepared.experiment
#check OwfCommit.PrintedCircuit.Static.Prepared.histories
#print axioms OwfCommit.PrintedCircuit.Static.Prepared.histories
#check OwfCommit.PrintedCircuit.Static.Prepared.install
#print axioms OwfCommit.PrintedCircuit.Static.Prepared.install
#check OwfCommit.PrintedCircuit.Static.Prepared.installed
#print axioms OwfCommit.PrintedCircuit.Static.Prepared.installed
#check OwfCommit.PrintedCircuit.Static.Prepared.lower
#print axioms OwfCommit.PrintedCircuit.Static.Prepared.lower
#check OwfCommit.PrintedCircuit.Static.Prepared.physical
#print axioms OwfCommit.PrintedCircuit.Static.Prepared.physical
#check OwfCommit.PrintedCircuit.Static.Prepared.raise
#print axioms OwfCommit.PrintedCircuit.Static.Prepared.raise
#check OwfCommit.PrintedCircuit.Static.Prepared.sound
#print axioms OwfCommit.PrintedCircuit.Static.Prepared.sound
#check OwfCommit.PrintedCircuit.Static.Prepared.strategy
#print axioms OwfCommit.PrintedCircuit.Static.Prepared.strategy
#check OwfCommit.PrintedCircuit.Static.Prepared.strategy_eq_install
#print axioms OwfCommit.PrintedCircuit.Static.Prepared.strategy_eq_install
#check OwfCommit.PrintedCircuit.Static.Prepared.strategy_iff
#print axioms OwfCommit.PrintedCircuit.Static.Prepared.strategy_iff
#check OwfCommit.PrintedCircuit.Static.Rows.Match
#print axioms OwfCommit.PrintedCircuit.Static.Rows.Match
#check OwfCommit.PrintedCircuit.Static.Rows.Match.binary_eq
#print axioms OwfCommit.PrintedCircuit.Static.Rows.Match.binary_eq
#check OwfCommit.PrintedCircuit.Static.Rows.Match.binary_joint
#print axioms OwfCommit.PrintedCircuit.Static.Rows.Match.binary_joint
#check OwfCommit.PrintedCircuit.Static.Rows.Match.branch
#print axioms OwfCommit.PrintedCircuit.Static.Rows.Match.branch
#check OwfCommit.PrintedCircuit.Static.Rows.Match.discard_eq
#print axioms OwfCommit.PrintedCircuit.Static.Rows.Match.discard_eq
#check OwfCommit.PrintedCircuit.Static.Rows.Match.discard_joint
#print axioms OwfCommit.PrintedCircuit.Static.Rows.Match.discard_joint
#check OwfCommit.PrintedCircuit.Static.Rows.Match.equivalent
#print axioms OwfCommit.PrintedCircuit.Static.Rows.Match.equivalent
#check OwfCommit.PrintedCircuit.Static.Rows.Match.initial_eq
#print axioms OwfCommit.PrintedCircuit.Static.Rows.Match.initial_eq
#check OwfCommit.PrintedCircuit.Static.Rows.Match.joint
#print axioms OwfCommit.PrintedCircuit.Static.Rows.Match.joint
#check OwfCommit.PrintedCircuit.Static.Rows.Match.mass
#print axioms OwfCommit.PrintedCircuit.Static.Rows.Match.mass
#check OwfCommit.PrintedCircuit.Static.Rows.Match.outcome_law
#print axioms OwfCommit.PrintedCircuit.Static.Rows.Match.outcome_law
#check OwfCommit.PrintedCircuit.Static.Rows.Match.posterior
#print axioms OwfCommit.PrintedCircuit.Static.Rows.Match.posterior
#check OwfCommit.PrintedCircuit.Static.Rows.Match.pullback_eq
#print axioms OwfCommit.PrintedCircuit.Static.Rows.Match.pullback_eq
#check OwfCommit.PrintedCircuit.Static.Rows.Match.run_eq
#print axioms OwfCommit.PrintedCircuit.Static.Rows.Match.run_eq
#check OwfCommit.PrintedCircuit.Static.Rows.Match.selected
#print axioms OwfCommit.PrintedCircuit.Static.Rows.Match.selected
#check OwfCommit.PrintedCircuit.Static.Rows.Match.sum_binary
#print axioms OwfCommit.PrintedCircuit.Static.Rows.Match.sum_binary
#check OwfCommit.PrintedCircuit.Static.Rows.Match.sum_kraus
#print axioms OwfCommit.PrintedCircuit.Static.Rows.Match.sum_kraus
#check OwfCommit.PrintedCircuit.Static.Rows.Match.sum_rows
#print axioms OwfCommit.PrintedCircuit.Static.Rows.Match.sum_rows
#check OwfCommit.PrintedCircuit.Static.Rows.Match.zero
#print axioms OwfCommit.PrintedCircuit.Static.Rows.Match.zero
#check OwfCommit.PrintedCircuit.Static.Rows.binary_row
#print axioms OwfCommit.PrintedCircuit.Static.Rows.binary_row
#check OwfCommit.PrintedCircuit.Static.Rows.bits_row
#print axioms OwfCommit.PrintedCircuit.Static.Rows.bits_row
#check OwfCommit.PrintedCircuit.Static.Rows.branch_row
#print axioms OwfCommit.PrintedCircuit.Static.Rows.branch_row
#check OwfCommit.PrintedCircuit.Static.Rows.discard_row
#print axioms OwfCommit.PrintedCircuit.Static.Rows.discard_row
#check OwfCommit.PrintedCircuit.Static.Rows.joint_row
#print axioms OwfCommit.PrintedCircuit.Static.Rows.joint_row
#check OwfCommit.PrintedCircuit.Static.Rows.place
#print axioms OwfCommit.PrintedCircuit.Static.Rows.place
#check OwfCommit.PrintedCircuit.Static.Rows.place_row
#print axioms OwfCommit.PrintedCircuit.Static.Rows.place_row
#check OwfCommit.PrintedCircuit.Static.Rows.report_row
#print axioms OwfCommit.PrintedCircuit.Static.Rows.report_row
#check OwfCommit.PrintedCircuit.Static.Sized.back
#print axioms OwfCommit.PrintedCircuit.Static.Sized.back
#check OwfCommit.PrintedCircuit.Static.Sized.clock_le
#print axioms OwfCommit.PrintedCircuit.Static.Sized.clock_le
#check OwfCommit.PrintedCircuit.Static.Sized.fits
#print axioms OwfCommit.PrintedCircuit.Static.Sized.fits
#check OwfCommit.PrintedCircuit.Static.Sized.fixed
#print axioms OwfCommit.PrintedCircuit.Static.Sized.fixed
#check OwfCommit.PrintedCircuit.Static.Sized.length
#print axioms OwfCommit.PrintedCircuit.Static.Sized.length
#check OwfCommit.PrintedCircuit.Static.Sized.parsed
#print axioms OwfCommit.PrintedCircuit.Static.Sized.parsed
#check OwfCommit.PrintedCircuit.Static.Sized.point
#print axioms OwfCommit.PrintedCircuit.Static.Sized.point
#check OwfCommit.PrintedCircuit.Static.Sized.recode
#print axioms OwfCommit.PrintedCircuit.Static.Sized.recode
#check OwfCommit.PrintedCircuit.Static.Sized.word
#print axioms OwfCommit.PrintedCircuit.Static.Sized.word
#check OwfCommit.PrintedCircuit.Static.Sized.write
#print axioms OwfCommit.PrintedCircuit.Static.Sized.write
#check OwfCommit.PrintedCircuit.Static.Sources
#print axioms OwfCommit.PrintedCircuit.Static.Sources
#check OwfCommit.PrintedCircuit.Static.Tag.address_eq
#print axioms OwfCommit.PrintedCircuit.Static.Tag.address_eq
#check OwfCommit.PrintedCircuit.Static.Tag.address_length
#print axioms OwfCommit.PrintedCircuit.Static.Tag.address_length
#check OwfCommit.PrintedCircuit.Static.Tag.encode
#print axioms OwfCommit.PrintedCircuit.Static.Tag.encode
#check OwfCommit.PrintedCircuit.Static.Tag.mark
#print axioms OwfCommit.PrintedCircuit.Static.Tag.mark
#check OwfCommit.PrintedCircuit.Static.Tag.marked_repr
#print axioms OwfCommit.PrintedCircuit.Static.Tag.marked_repr
#check OwfCommit.PrintedCircuit.Static.Tag.split
#print axioms OwfCommit.PrintedCircuit.Static.Tag.split
#check OwfCommit.PrintedCircuit.Static.Verifier.Agreement
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.Agreement
#check OwfCommit.PrintedCircuit.Static.Verifier.Before
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.Before
#check OwfCommit.PrintedCircuit.Static.Verifier.RoundLaw
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.RoundLaw
#check OwfCommit.PrintedCircuit.Static.Verifier.Sessions
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.Sessions
#check OwfCommit.PrintedCircuit.Static.Verifier.Sessions.actual_eq
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.Sessions.actual_eq
#check OwfCommit.PrintedCircuit.Static.Verifier.Sessions.monitor
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.Sessions.monitor
#check OwfCommit.PrintedCircuit.Static.Verifier.Sessions.repeated
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.Sessions.repeated
#check OwfCommit.PrintedCircuit.Static.Verifier.Sessions.rounds
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.Sessions.rounds
#check OwfCommit.PrintedCircuit.Static.Verifier.Sessions.silent
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.Sessions.silent
#check OwfCommit.PrintedCircuit.Static.Verifier.Shared
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.Shared
#check OwfCommit.PrintedCircuit.Static.Verifier.agreement
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.agreement
#check OwfCommit.PrintedCircuit.Static.Verifier.at_clock
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.at_clock
#check OwfCommit.PrintedCircuit.Static.Verifier.class_iff
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.class_iff
#check OwfCommit.PrintedCircuit.Static.Verifier.padded_of_program
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.padded_of_program
#check OwfCommit.PrintedCircuit.Static.Verifier.from_format
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.from_format
#check OwfCommit.PrintedCircuit.Static.Verifier.law
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.law
#check OwfCommit.PrintedCircuit.Static.Verifier.law_eq_iff
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.law_eq_iff
#check OwfCommit.PrintedCircuit.Static.Verifier.nativeActual
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.nativeActual
#check OwfCommit.PrintedCircuit.Static.Verifier.original
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.original
#check OwfCommit.PrintedCircuit.Static.Verifier.packets
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.packets
#check OwfCommit.PrintedCircuit.Static.Verifier.reachable
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.reachable
#check OwfCommit.PrintedCircuit.Static.Verifier.ready
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.ready
#check OwfCommit.PrintedCircuit.Static.Verifier.same_circuit_of_equal_size
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.same_circuit_of_equal_size
#check OwfCommit.PrintedCircuit.Static.Verifier.session_iff
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.session_iff
#check OwfCommit.PrintedCircuit.Static.Verifier.shared_iff
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.shared_iff
#check OwfCommit.PrintedCircuit.Static.Verifier.traffic
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.traffic
#check OwfCommit.PrintedCircuit.Static.Verifier.traffic_for
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.traffic_for
#check OwfCommit.PrintedCircuit.Static.Verifier.unguarded
#print axioms OwfCommit.PrintedCircuit.Static.Verifier.unguarded
#check OwfCommit.PrintedCircuit.Static.Window.Agreement
#print axioms OwfCommit.PrintedCircuit.Static.Window.Agreement
#check OwfCommit.PrintedCircuit.Static.Window.Aligned
#print axioms OwfCommit.PrintedCircuit.Static.Window.Aligned
#check OwfCommit.PrintedCircuit.Static.Window.Aligned.effect
#print axioms OwfCommit.PrintedCircuit.Static.Window.Aligned.effect
#check OwfCommit.PrintedCircuit.Static.Window.Aligned.equivalent
#print axioms OwfCommit.PrintedCircuit.Static.Window.Aligned.equivalent
#check OwfCommit.PrintedCircuit.Static.Window.Aligned.run
#print axioms OwfCommit.PrintedCircuit.Static.Window.Aligned.run
#check OwfCommit.PrintedCircuit.Static.Window.Aligned.test
#print axioms OwfCommit.PrintedCircuit.Static.Window.Aligned.test
#check OwfCommit.PrintedCircuit.Static.Window.Aligned.trace
#print axioms OwfCommit.PrintedCircuit.Static.Window.Aligned.trace
#check OwfCommit.PrintedCircuit.Static.Window.Aligned.trace_joint
#print axioms OwfCommit.PrintedCircuit.Static.Window.Aligned.trace_joint
#check OwfCommit.PrintedCircuit.Static.Window.Argument
#print axioms OwfCommit.PrintedCircuit.Static.Window.Argument
#check OwfCommit.PrintedCircuit.Static.Window.Box
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box
#check OwfCommit.PrintedCircuit.Static.Window.Box.Before
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.Before
#check OwfCommit.PrintedCircuit.Static.Window.Box.Cost
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.Cost
#check OwfCommit.PrintedCircuit.Static.Window.Box.Domain
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.Domain
#check OwfCommit.PrintedCircuit.Static.Window.Box.Outcome
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.Outcome
#check OwfCommit.PrintedCircuit.Static.Window.Box.Realizes
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.Realizes
#check OwfCommit.PrintedCircuit.Static.Window.Box.Realizes.graph
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.Realizes.graph
#check OwfCommit.PrintedCircuit.Static.Window.Box.Realizes.graph_joint
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.Realizes.graph_joint
#check OwfCommit.PrintedCircuit.Static.Window.Box.Realizes.prepare
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.Realizes.prepare
#check OwfCommit.PrintedCircuit.Static.Window.Box.Realizes.prepare_joint
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.Realizes.prepare_joint
#check OwfCommit.PrintedCircuit.Static.Window.Box.Realizes.read
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.Realizes.read
#check OwfCommit.PrintedCircuit.Static.Window.Box.Realizes.read_joint
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.Realizes.read_joint
#check OwfCommit.PrintedCircuit.Static.Window.Box.Realizes.send
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.Realizes.send
#check OwfCommit.PrintedCircuit.Static.Window.Box.Realizes.send_joint
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.Realizes.send_joint
#check OwfCommit.PrintedCircuit.Static.Window.Box.act
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.act
#check OwfCommit.PrintedCircuit.Static.Window.Box.actual
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.actual
#check OwfCommit.PrintedCircuit.Static.Window.Box.actual_le
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.actual_le
#check OwfCommit.PrintedCircuit.Static.Window.Box.answer
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.answer
#check OwfCommit.PrintedCircuit.Static.Window.Box.at_width
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.at_width
#check OwfCommit.PrintedCircuit.Static.Window.Box.bit_rows
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.bit_rows
#check OwfCommit.PrintedCircuit.Static.Window.Box.branchCost
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.branchCost
#check OwfCommit.PrintedCircuit.Static.Window.Box.branch_poly
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.branch_poly
#check OwfCommit.PrintedCircuit.Static.Window.Box.call
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.call
#check OwfCommit.PrintedCircuit.Static.Window.Box.cap
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.cap
#check OwfCommit.PrintedCircuit.Static.Window.Box.clip
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.clip
#check OwfCommit.PrintedCircuit.Static.Window.Box.column
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.column
#check OwfCommit.PrintedCircuit.Static.Window.Box.complete
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.complete
#check OwfCommit.PrintedCircuit.Static.Window.Box.cost
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.cost
#check OwfCommit.PrintedCircuit.Static.Window.Box.count
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.count
#check OwfCommit.PrintedCircuit.Static.Window.Box.data
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.data
#check OwfCommit.PrintedCircuit.Static.Window.Box.deciding
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.deciding
#check OwfCommit.PrintedCircuit.Static.Window.Box.deciding_effect
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.deciding_effect
#check OwfCommit.PrintedCircuit.Static.Window.Box.deciding_joint
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.deciding_joint
#check OwfCommit.PrintedCircuit.Static.Window.Box.dispatch
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.dispatch
#check OwfCommit.PrintedCircuit.Static.Window.Box.dispatch_take
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.dispatch_take
#check OwfCommit.PrintedCircuit.Static.Window.Box.earlyCost
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.earlyCost
#check OwfCommit.PrintedCircuit.Static.Window.Box.earlyReader
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.earlyReader
#check OwfCommit.PrintedCircuit.Static.Window.Box.early_poly
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.early_poly
#check OwfCommit.PrintedCircuit.Static.Window.Box.early_runs
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.early_runs
#check OwfCommit.PrintedCircuit.Static.Window.Box.encoder
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.encoder
#check OwfCommit.PrintedCircuit.Static.Window.Box.exponent
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.exponent
#check OwfCommit.PrintedCircuit.Static.Window.Box.extra
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.extra
#check OwfCommit.PrintedCircuit.Static.Window.Box.extra_code
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.extra_code
#check OwfCommit.PrintedCircuit.Static.Window.Box.feedback
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.feedback
#check OwfCommit.PrintedCircuit.Static.Window.Box.first
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.first
#check OwfCommit.PrintedCircuit.Static.Window.Box.first_le
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.first_le
#check OwfCommit.PrintedCircuit.Static.Window.Box.forget
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.forget
#check OwfCommit.PrintedCircuit.Static.Window.Box.forget_eq
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.forget_eq
#check OwfCommit.PrintedCircuit.Static.Window.Box.graph_joint
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.graph_joint
#check OwfCommit.PrintedCircuit.Static.Window.Box.graph_rows
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.graph_rows
#check OwfCommit.PrintedCircuit.Static.Window.Box.graph_run
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.graph_run
#check OwfCommit.PrintedCircuit.Static.Window.Box.install
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.install
#check OwfCommit.PrintedCircuit.Static.Window.Box.install_answer
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.install_answer
#check OwfCommit.PrintedCircuit.Static.Window.Box.install_first
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.install_first
#check OwfCommit.PrintedCircuit.Static.Window.Box.label
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.label
#check OwfCommit.PrintedCircuit.Static.Window.Box.label_eq
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.label_eq
#check OwfCommit.PrintedCircuit.Static.Window.Box.label_outcome
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.label_outcome
#check OwfCommit.PrintedCircuit.Static.Window.Box.later
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.later
#check OwfCommit.PrintedCircuit.Static.Window.Box.load_next
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.load_next
#check OwfCommit.PrintedCircuit.Static.Window.Box.load_source
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.load_source
#check OwfCommit.PrintedCircuit.Static.Window.Box.loaded
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.loaded
#check OwfCommit.PrintedCircuit.Static.Window.Box.loaded_eq
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.loaded_eq
#check OwfCommit.PrintedCircuit.Static.Window.Box.move
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.move
#check OwfCommit.PrintedCircuit.Static.Window.Box.move_branch
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.move_branch
#check OwfCommit.PrintedCircuit.Static.Window.Box.move_eq
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.move_eq
#check OwfCommit.PrintedCircuit.Static.Window.Box.needed
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.needed
#check OwfCommit.PrintedCircuit.Static.Window.Box.needed_poly
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.needed_poly
#check OwfCommit.PrintedCircuit.Static.Window.Box.observer
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.observer
#check OwfCommit.PrintedCircuit.Static.Window.Box.observer_runs
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.observer_runs
#check OwfCommit.PrintedCircuit.Static.Window.Box.preparing
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.preparing
#check OwfCommit.PrintedCircuit.Static.Window.Box.preparing_apply
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.preparing_apply
#check OwfCommit.PrintedCircuit.Static.Window.Box.preparing_joint
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.preparing_joint
#check OwfCommit.PrintedCircuit.Static.Window.Box.program
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.program
#check OwfCommit.PrintedCircuit.Static.Window.Box.read
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.read
#check OwfCommit.PrintedCircuit.Static.Window.Box.read_code
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.read_code
#check OwfCommit.PrintedCircuit.Static.Window.Box.read_computes
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.read_computes
#check OwfCommit.PrintedCircuit.Static.Window.Box.read_first
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.read_first
#check OwfCommit.PrintedCircuit.Static.Window.Box.ready
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.ready
#check OwfCommit.PrintedCircuit.Static.Window.Box.reserve
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.reserve
#check OwfCommit.PrintedCircuit.Static.Window.Box.room_take
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.room_take
#check OwfCommit.PrintedCircuit.Static.Window.Box.row
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.row
#check OwfCommit.PrintedCircuit.Static.Window.Box.row_eq
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.row_eq
#check OwfCommit.PrintedCircuit.Static.Window.Box.row_outcome
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.row_outcome
#check OwfCommit.PrintedCircuit.Static.Window.Box.same_circuit_at_parameter
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.same_circuit_at_parameter
#check OwfCommit.PrintedCircuit.Static.Window.Box.saturated
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.saturated
#check OwfCommit.PrintedCircuit.Static.Window.Box.scan
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.scan
#check OwfCommit.PrintedCircuit.Static.Window.Box.scan_clip
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.scan_clip
#check OwfCommit.PrintedCircuit.Static.Window.Box.scan_poly
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.scan_poly
#check OwfCommit.PrintedCircuit.Static.Window.Box.seed
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.seed
#check OwfCommit.PrintedCircuit.Static.Window.Box.sending
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.sending
#check OwfCommit.PrintedCircuit.Static.Window.Box.sending_joint
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.sending_joint
#check OwfCommit.PrintedCircuit.Static.Window.Box.sending_run
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.sending_run
#check OwfCommit.PrintedCircuit.Static.Window.Box.sizer
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.sizer
#check OwfCommit.PrintedCircuit.Static.Window.Box.slots
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.slots
#check OwfCommit.PrintedCircuit.Static.Window.Box.slots_code
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.slots_code
#check OwfCommit.PrintedCircuit.Static.Window.Box.slots_eq
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.slots_eq
#check OwfCommit.PrintedCircuit.Static.Window.Box.slots_poly
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.slots_poly
#check OwfCommit.PrintedCircuit.Static.Window.Box.time
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.time
#check OwfCommit.PrintedCircuit.Static.Window.Box.time_poly
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.time_poly
#check OwfCommit.PrintedCircuit.Static.Window.Box.tmCost
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.tmCost
#check OwfCommit.PrintedCircuit.Static.Window.Box.together
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.together
#check OwfCommit.PrintedCircuit.Static.Window.Box.two
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.two
#check OwfCommit.PrintedCircuit.Static.Window.Box.two_eq
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.two_eq
#check OwfCommit.PrintedCircuit.Static.Window.Box.uniform_dispatch
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.uniform_dispatch
#check OwfCommit.PrintedCircuit.Static.Window.Box.visible
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.visible
#check OwfCommit.PrintedCircuit.Static.Window.Box.window
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.window
#check OwfCommit.PrintedCircuit.Static.Window.Box.wrapped
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.wrapped
#check OwfCommit.PrintedCircuit.Static.Window.Commitment
#print axioms OwfCommit.PrintedCircuit.Static.Window.Commitment
#check OwfCommit.PrintedCircuit.Static.Window.Covers
#print axioms OwfCommit.PrintedCircuit.Static.Window.Covers
#check OwfCommit.PrintedCircuit.Static.Window.Covers.full
#print axioms OwfCommit.PrintedCircuit.Static.Window.Covers.full
#check OwfCommit.PrintedCircuit.Static.Window.Covers.result
#print axioms OwfCommit.PrintedCircuit.Static.Window.Covers.result
#check OwfCommit.PrintedCircuit.Static.Window.Covers.select
#print axioms OwfCommit.PrintedCircuit.Static.Window.Covers.select
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.BitsAt
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.BitsAt
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.Cost
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.Cost
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.OpenLog
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.OpenLog
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.Physical
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.Physical
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.SendLog
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.SendLog
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.Session
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.Session
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.binding_iff
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.binding_iff
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.budget
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.budget
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.budget_poly
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.budget_poly
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.charge
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.charge
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.class_iff
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.class_iff
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.cost
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.cost
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.decision
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.decision
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.device
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.device
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.endCharge
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.endCharge
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.end_le
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.end_le
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.execution
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.execution
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.game
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.game
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.gap_eq
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.gap_eq
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.install
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.install
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.install_same
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.install_same
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.interpreter
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.interpreter
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.label
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.label
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.lift
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.lift
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.lower
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.lower
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.physical
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.physical
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.prepare
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.prepare
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.raise
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.raise
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.send
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.send
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.sendCharge
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.sendCharge
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.send_le
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.send_le
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.session
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.session
#check OwfCommit.PrintedCircuit.Static.Window.Mode
#print axioms OwfCommit.PrintedCircuit.Static.Window.Mode
#check OwfCommit.PrintedCircuit.Static.Window.Mode.bytes
#print axioms OwfCommit.PrintedCircuit.Static.Window.Mode.bytes
#check OwfCommit.PrintedCircuit.Static.Window.Mode.bytes_computes
#print axioms OwfCommit.PrintedCircuit.Static.Window.Mode.bytes_computes
#check OwfCommit.PrintedCircuit.Static.Window.Mode.code
#print axioms OwfCommit.PrintedCircuit.Static.Window.Mode.code
#check OwfCommit.PrintedCircuit.Static.Window.Mode.early
#print axioms OwfCommit.PrintedCircuit.Static.Window.Mode.early
#check OwfCommit.PrintedCircuit.Static.Window.Mode.enabled_computes
#print axioms OwfCommit.PrintedCircuit.Static.Window.Mode.enabled_computes
#check OwfCommit.PrintedCircuit.Static.Window.Mode.generated
#print axioms OwfCommit.PrintedCircuit.Static.Window.Mode.generated
#check OwfCommit.PrintedCircuit.Static.Window.Mode.length
#print axioms OwfCommit.PrintedCircuit.Static.Window.Mode.length
#check OwfCommit.PrintedCircuit.Static.Window.Mode.prefix
#print axioms OwfCommit.PrintedCircuit.Static.Window.Mode.prefix
#check OwfCommit.PrintedCircuit.Static.Window.Mode.prefix_bound
#print axioms OwfCommit.PrintedCircuit.Static.Window.Mode.prefix_bound
#check OwfCommit.PrintedCircuit.Static.Window.Mode.prefix_code
#print axioms OwfCommit.PrintedCircuit.Static.Window.Mode.prefix_code
#check OwfCommit.PrintedCircuit.Static.Window.Mode.prefix_computes
#print axioms OwfCommit.PrintedCircuit.Static.Window.Mode.prefix_computes
#check OwfCommit.PrintedCircuit.Static.Window.Mode.raw
#print axioms OwfCommit.PrintedCircuit.Static.Window.Mode.raw
#check OwfCommit.PrintedCircuit.Static.Window.Mode.raw_computes
#print axioms OwfCommit.PrintedCircuit.Static.Window.Mode.raw_computes
#check OwfCommit.PrintedCircuit.Static.Window.Mode.read_computes
#print axioms OwfCommit.PrintedCircuit.Static.Window.Mode.read_computes
#check OwfCommit.PrintedCircuit.Static.Window.Mode.report
#print axioms OwfCommit.PrintedCircuit.Static.Window.Mode.report
#check OwfCommit.PrintedCircuit.Static.Window.Mode.response
#print axioms OwfCommit.PrintedCircuit.Static.Window.Mode.response
#check OwfCommit.PrintedCircuit.Static.Window.Mode.test
#print axioms OwfCommit.PrintedCircuit.Static.Window.Mode.test
#check OwfCommit.PrintedCircuit.Static.Window.Mode.test_computes
#print axioms OwfCommit.PrintedCircuit.Static.Window.Mode.test_computes
#check OwfCommit.PrintedCircuit.Static.Window.Mode.value
#print axioms OwfCommit.PrintedCircuit.Static.Window.Mode.value
#check OwfCommit.PrintedCircuit.Static.Window.Mode.value_code
#print axioms OwfCommit.PrintedCircuit.Static.Window.Mode.value_code
#check OwfCommit.PrintedCircuit.Static.Window.Mode.value_computes
#print axioms OwfCommit.PrintedCircuit.Static.Window.Mode.value_computes
#check OwfCommit.PrintedCircuit.Static.Window.SameGames
#print axioms OwfCommit.PrintedCircuit.Static.Window.SameGames
#check OwfCommit.PrintedCircuit.Static.Window.SameGames.experiment
#print axioms OwfCommit.PrintedCircuit.Static.Window.SameGames.experiment
#check OwfCommit.PrintedCircuit.Static.Window.SameGames.history_eq
#print axioms OwfCommit.PrintedCircuit.Static.Window.SameGames.history_eq
#check OwfCommit.PrintedCircuit.Static.Window.SameGames.symm
#print axioms OwfCommit.PrintedCircuit.Static.Window.SameGames.symm
#check OwfCommit.PrintedCircuit.Static.Window.SameGames.trans
#print axioms OwfCommit.PrintedCircuit.Static.Window.SameGames.trans
#check OwfCommit.PrintedCircuit.Static.Window.SameOpening
#print axioms OwfCommit.PrintedCircuit.Static.Window.SameOpening
#check OwfCommit.PrintedCircuit.Static.Window.SameOpening.gap
#print axioms OwfCommit.PrintedCircuit.Static.Window.SameOpening.gap
#check OwfCommit.PrintedCircuit.Static.Window.SameOpening.symm
#print axioms OwfCommit.PrintedCircuit.Static.Window.SameOpening.symm
#check OwfCommit.PrintedCircuit.Static.Window.SameOpening.trans
#print axioms OwfCommit.PrintedCircuit.Static.Window.SameOpening.trans
#check OwfCommit.PrintedCircuit.Static.Window.Station
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station
#check OwfCommit.PrintedCircuit.Static.Window.Station.Charge
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.Charge
#check OwfCommit.PrintedCircuit.Static.Window.Station.Cost
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.Cost
#check OwfCommit.PrintedCircuit.Static.Window.Station.Supported
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.Supported
#check OwfCommit.PrintedCircuit.Static.Window.Station.actual
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.actual
#check OwfCommit.PrintedCircuit.Static.Window.Station.bootCost
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.bootCost
#check OwfCommit.PrintedCircuit.Static.Window.Station.budget
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.budget
#check OwfCommit.PrintedCircuit.Static.Window.Station.charge_le
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.charge_le
#check OwfCommit.PrintedCircuit.Static.Window.Station.chargeable
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.chargeable
#check OwfCommit.PrintedCircuit.Static.Window.Station.charged
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.charged
#check OwfCommit.PrintedCircuit.Static.Window.Station.cost
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.cost
#check OwfCommit.PrintedCircuit.Static.Window.Station.experiment
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.experiment
#check OwfCommit.PrintedCircuit.Static.Window.Station.experiments
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.experiments
#check OwfCommit.PrintedCircuit.Static.Window.Station.extra
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.extra
#check OwfCommit.PrintedCircuit.Static.Window.Station.generated
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.generated
#check OwfCommit.PrintedCircuit.Static.Window.Station.histories
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.histories
#check OwfCommit.PrintedCircuit.Static.Window.Station.install
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.install
#check OwfCommit.PrintedCircuit.Static.Window.Station.install_same
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.install_same
#check OwfCommit.PrintedCircuit.Static.Window.Station.lift
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.lift
#check OwfCommit.PrintedCircuit.Static.Window.Station.limit
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.limit
#check OwfCommit.PrintedCircuit.Static.Window.Station.limit_poly
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.limit_poly
#check OwfCommit.PrintedCircuit.Static.Window.Station.lower
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.lower
#check OwfCommit.PrintedCircuit.Static.Window.Station.memory
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.memory
#check OwfCommit.PrintedCircuit.Static.Window.Station.polynomial
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.polynomial
#check OwfCommit.PrintedCircuit.Static.Window.Station.printCost
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.printCost
#check OwfCommit.PrintedCircuit.Static.Window.Station.raise
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.raise
#check OwfCommit.PrintedCircuit.Static.Window.Station.result
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.result
#check OwfCommit.PrintedCircuit.Static.Window.Station.sound_iff
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.sound_iff
#check OwfCommit.PrintedCircuit.Static.Window.Station.strategy
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.strategy
#check OwfCommit.PrintedCircuit.Static.Window.Station.sum_le
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.sum_le
#check OwfCommit.PrintedCircuit.Static.Window.Station.support
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.support
#check OwfCommit.PrintedCircuit.Static.Window.Station.supported
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.supported
#check OwfCommit.PrintedCircuit.Static.Window.Station.target
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.target
#check OwfCommit.PrintedCircuit.Static.Window.Station.worst
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.worst
#check OwfCommit.PrintedCircuit.Static.Window.agreement
#print axioms OwfCommit.PrintedCircuit.Static.Window.agreement
#check OwfCommit.PrintedCircuit.Static.Window.argument
#print axioms OwfCommit.PrintedCircuit.Static.Window.argument
#check OwfCommit.PrintedCircuit.Static.Window.body
#print axioms OwfCommit.PrintedCircuit.Static.Window.body
#check OwfCommit.PrintedCircuit.Static.Window.bounded
#print axioms OwfCommit.PrintedCircuit.Static.Window.bounded
#check OwfCommit.PrintedCircuit.Static.Window.capacity
#print axioms OwfCommit.PrintedCircuit.Static.Window.capacity
#check OwfCommit.PrintedCircuit.Static.Window.capacity_poly
#print axioms OwfCommit.PrintedCircuit.Static.Window.capacity_poly
#check OwfCommit.PrintedCircuit.Static.Window.commitment
#print axioms OwfCommit.PrintedCircuit.Static.Window.commitment
#check OwfCommit.PrintedCircuit.Static.Window.covers
#print axioms OwfCommit.PrintedCircuit.Static.Window.covers
#check OwfCommit.PrintedCircuit.Static.Window.filler
#print axioms OwfCommit.PrintedCircuit.Static.Window.filler
#check OwfCommit.PrintedCircuit.Static.Window.frame_ok
#print axioms OwfCommit.PrintedCircuit.Static.Window.frame_ok
#check OwfCommit.PrintedCircuit.Static.Window.games
#print axioms OwfCommit.PrintedCircuit.Static.Window.games
#check OwfCommit.PrintedCircuit.Static.Window.length
#print axioms OwfCommit.PrintedCircuit.Static.Window.length
#check OwfCommit.PrintedCircuit.Static.Window.padded
#print axioms OwfCommit.PrintedCircuit.Static.Window.padded
#check OwfCommit.PrintedCircuit.Static.Window.publish
#print axioms OwfCommit.PrintedCircuit.Static.Window.publish
#check OwfCommit.PrintedCircuit.Static.Window.realize
#print axioms OwfCommit.PrintedCircuit.Static.Window.realize
#check OwfCommit.PrintedCircuit.Static.Window.size
#print axioms OwfCommit.PrintedCircuit.Static.Window.size
#check OwfCommit.PrintedCircuit.Static.Window.unpadded
#print axioms OwfCommit.PrintedCircuit.Static.Window.unpadded
#check OwfCommit.PrintedCircuit.Static.Window.word
#print axioms OwfCommit.PrintedCircuit.Static.Window.word
#check OwfCommit.PrintedCircuit.Static.Window.word_fits
#print axioms OwfCommit.PrintedCircuit.Static.Window.word_fits
#check OwfCommit.PrintedCircuit.Static.Window.word_n
#print axioms OwfCommit.PrintedCircuit.Static.Window.word_n
#check OwfCommit.PrintedCircuit.Static.Window.word_w
#print axioms OwfCommit.PrintedCircuit.Static.Window.word_w
#check OwfCommit.PrintedCircuit.Static.advance
#print axioms OwfCommit.PrintedCircuit.Static.advance
#check OwfCommit.PrintedCircuit.Static.boot_ready
#print axioms OwfCommit.PrintedCircuit.Static.boot_ready
#check OwfCommit.PrintedCircuit.Static.fixed_lists
#print axioms OwfCommit.PrintedCircuit.Static.fixed_lists
#check OwfCommit.PrintedCircuit.Static.sources
#print axioms OwfCommit.PrintedCircuit.Static.sources
#check OwfCommit.CircuitTheorems.Argument.precomputed_verifier
#print axioms OwfCommit.CircuitTheorems.Argument.precomputed_verifier
#check OwfCommit.CircuitTheorems.Argument.finite_verifier
#print axioms OwfCommit.CircuitTheorems.Argument.finite_verifier
#check OwfCommit.CircuitTheorems.PrecomputedVerifierSecurity
#print axioms OwfCommit.CircuitTheorems.PrecomputedVerifierSecurity
#check OwfCommit.CircuitTheorems.FiniteVerifierSecurity
#print axioms OwfCommit.CircuitTheorems.FiniteVerifierSecurity
#check OwfCommit.CircuitTheorems.Result.precomputed_verifier
#print axioms OwfCommit.CircuitTheorems.Result.precomputed_verifier
#check OwfCommit.CircuitTheorems.Result.finite_verifier
#print axioms OwfCommit.CircuitTheorems.Result.finite_verifier
#check OwfCommit.CircuitTheorems.Result.soundness_with_preparation
#print axioms OwfCommit.CircuitTheorems.Result.soundness_with_preparation

/- A separate measurement tape, supported histories and worst-case costs. -/
#check OwfCommit.PrintedCircuit.Static.Window.Box.Compares
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.Compares
#check OwfCommit.PrintedCircuit.Static.Window.Box.Compares.effect
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.Compares.effect
#check OwfCommit.PrintedCircuit.Static.Window.Box.Compares.equivalent
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.Compares.equivalent
#check OwfCommit.PrintedCircuit.Static.Window.Box.Compares.run
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.Compares.run
#check OwfCommit.PrintedCircuit.Static.Window.Box.Compares.test
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.Compares.test
#check OwfCommit.PrintedCircuit.Static.Window.Box.Compares.trace
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.Compares.trace
#check OwfCommit.PrintedCircuit.Static.Window.Box.Compares.trace_joint
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.Compares.trace_joint
#check OwfCommit.PrintedCircuit.Static.Window.Box.FullCost
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.FullCost
#check OwfCommit.PrintedCircuit.Static.Window.Box.broaden
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.broaden
#check OwfCommit.PrintedCircuit.Static.Window.Box.extend
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.extend
#check OwfCommit.PrintedCircuit.Static.Window.Box.fullAct
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.fullAct
#check OwfCommit.PrintedCircuit.Static.Window.Box.fullActual
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.fullActual
#check OwfCommit.PrintedCircuit.Static.Window.Box.fullActual_le
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.fullActual_le
#check OwfCommit.PrintedCircuit.Static.Window.Box.fullBranchCost
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.fullBranchCost
#check OwfCommit.PrintedCircuit.Static.Window.Box.fullBranch_poly
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.fullBranch_poly
#check OwfCommit.PrintedCircuit.Static.Window.Box.fullCost
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.fullCost
#check OwfCommit.PrintedCircuit.Static.Window.Box.fullFirst_le
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.fullFirst_le
#check OwfCommit.PrintedCircuit.Static.Window.Box.fullMove
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.fullMove
#check OwfCommit.PrintedCircuit.Static.Window.Box.fullMove_branch
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.fullMove_branch
#check OwfCommit.PrintedCircuit.Static.Window.Box.fullMove_eq
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.fullMove_eq
#check OwfCommit.PrintedCircuit.Static.Window.Box.fullObserver_runs
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.fullObserver_runs
#check OwfCommit.PrintedCircuit.Static.Window.Box.fullTime
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.fullTime
#check OwfCommit.PrintedCircuit.Static.Window.Box.fullTime_poly
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.fullTime_poly
#check OwfCommit.PrintedCircuit.Static.Window.Box.fullTogether
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.fullTogether
#check OwfCommit.PrintedCircuit.Static.Window.Box.fullTwo
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.fullTwo
#check OwfCommit.PrintedCircuit.Static.Window.Box.fullTwo_eq
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.fullTwo_eq
#check OwfCommit.PrintedCircuit.Static.Window.Box.full_at_width
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.full_at_width
#check OwfCommit.PrintedCircuit.Static.Window.Box.mask
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.mask
#check OwfCommit.PrintedCircuit.Static.Window.Box.mask_forget
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.mask_forget
#check OwfCommit.PrintedCircuit.Static.Window.Box.mask_fullMove
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.mask_fullMove
#check OwfCommit.PrintedCircuit.Static.Window.Box.mask_fullTwo
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.mask_fullTwo
#check OwfCommit.PrintedCircuit.Static.Window.Box.width_bound
#print axioms OwfCommit.PrintedCircuit.Static.Window.Box.width_bound
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.FullCost
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.FullCost
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.FullPhysical
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.FullPhysical
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.Short
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.Short
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.full
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.full
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.fullBudget
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.fullBudget
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.fullBudget_poly
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.fullBudget_poly
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.fullCharge
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.fullCharge
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.fullCost
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.fullCost
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.fullDecision
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.fullDecision
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.fullEndCharge
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.fullEndCharge
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.fullEnd_le
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.fullEnd_le
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.fullExecution
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.fullExecution
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.fullInterpreter
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.fullInterpreter
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.fullPhysical
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.fullPhysical
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.fullSend
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.fullSend
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.fullSendCharge
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.fullSendCharge
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.fullSend_le
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.fullSend_le
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.fullSession
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.fullSession
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.full_binding_iff
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.full_binding_iff
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.full_class_iff
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.full_class_iff
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.full_gap_eq
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.full_gap_eq
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.finite_of_full_reader
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.finite_of_full_reader
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.full_reader_of_finite
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.full_reader_of_finite
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.mask
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.mask
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.mask_full
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.mask_full
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.replace
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.replace
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.short
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.short
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.transfer
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.transfer
#check OwfCommit.PrintedCircuit.Static.Window.FixedBit.widen
#print axioms OwfCommit.PrintedCircuit.Static.Window.FixedBit.widen
#check OwfCommit.PrintedCircuit.Static.Window.FullAgreement
#print axioms OwfCommit.PrintedCircuit.Static.Window.FullAgreement
#check OwfCommit.PrintedCircuit.Static.Window.FullArgument
#print axioms OwfCommit.PrintedCircuit.Static.Window.FullArgument
#check OwfCommit.PrintedCircuit.Static.Window.FullCommitment
#print axioms OwfCommit.PrintedCircuit.Static.Window.FullCommitment
#check OwfCommit.PrintedCircuit.Static.Window.Responses
#print axioms OwfCommit.PrintedCircuit.Static.Window.Responses
#check OwfCommit.PrintedCircuit.Static.Window.SameGames.play
#print axioms OwfCommit.PrintedCircuit.Static.Window.SameGames.play
#check OwfCommit.PrintedCircuit.Static.Window.SamePlay
#print axioms OwfCommit.PrintedCircuit.Static.Window.SamePlay
#check OwfCommit.PrintedCircuit.Static.Window.SamePlay.experiment
#print axioms OwfCommit.PrintedCircuit.Static.Window.SamePlay.experiment
#check OwfCommit.PrintedCircuit.Static.Window.SamePlay.history
#print axioms OwfCommit.PrintedCircuit.Static.Window.SamePlay.history
#check OwfCommit.PrintedCircuit.Static.Window.SamePlay.symm
#print axioms OwfCommit.PrintedCircuit.Static.Window.SamePlay.symm
#check OwfCommit.PrintedCircuit.Static.Window.SamePlay.trans
#print axioms OwfCommit.PrintedCircuit.Static.Window.SamePlay.trans
#check OwfCommit.PrintedCircuit.Static.Window.SizeBound
#print axioms OwfCommit.PrintedCircuit.Static.Window.SizeBound
#check OwfCommit.PrintedCircuit.Static.Window.SizeBound.report_sum
#print axioms OwfCommit.PrintedCircuit.Static.Window.SizeBound.report_sum
#check OwfCommit.PrintedCircuit.Static.Window.Station.Full.actual_count
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.Full.actual_count
#check OwfCommit.PrintedCircuit.Static.Window.Station.Full.after
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.Full.after
#check OwfCommit.PrintedCircuit.Static.Window.Station.Full.branch
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.Full.branch
#check OwfCommit.PrintedCircuit.Static.Window.Station.Full.branch_shape
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.Full.branch_shape
#check OwfCommit.PrintedCircuit.Static.Window.Station.Full.erased
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.Full.erased
#check OwfCommit.PrintedCircuit.Static.Window.Station.Full.joint
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.Full.joint
#check OwfCommit.PrintedCircuit.Static.Window.Station.Full.machines
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.Full.machines
#check OwfCommit.PrintedCircuit.Static.Window.Station.Full.packets
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.Full.packets
#check OwfCommit.PrintedCircuit.Static.Window.Station.Full.result
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.Full.result
#check OwfCommit.PrintedCircuit.Static.Window.Station.Full.sample
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.Full.sample
#check OwfCommit.PrintedCircuit.Static.Window.Station.Full.shape
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.Full.shape
#check OwfCommit.PrintedCircuit.Static.Window.Station.Full.split
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.Full.split
#check OwfCommit.PrintedCircuit.Static.Window.Station.Full.supported
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.Full.supported
#check OwfCommit.PrintedCircuit.Static.Window.Station.Full.trace
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.Full.trace
#check OwfCommit.PrintedCircuit.Static.Window.Station.FullCharge
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.FullCharge
#check OwfCommit.PrintedCircuit.Static.Window.Station.FullCost
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.FullCost
#check OwfCommit.PrintedCircuit.Static.Window.Station.FullSupported
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.FullSupported
#check OwfCommit.PrintedCircuit.Static.Window.Station.Journey.Local
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.Journey.Local
#check OwfCommit.PrintedCircuit.Static.Window.Station.Journey.Local.bits
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.Journey.Local.bits
#check OwfCommit.PrintedCircuit.Static.Window.Station.Journey.Local.edges
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.Journey.Local.edges
#check OwfCommit.PrintedCircuit.Static.Window.Station.Journey.Local.run
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.Journey.Local.run
#check OwfCommit.PrintedCircuit.Static.Window.Station.Journey.Local.step
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.Journey.Local.step
#check OwfCommit.PrintedCircuit.Static.Window.Station.Journey.Valid
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.Journey.Valid
#check OwfCommit.PrintedCircuit.Static.Window.Station.Journey.prefix_eq
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.Journey.prefix_eq
#check OwfCommit.PrintedCircuit.Static.Window.Station.Journey.reports
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.Journey.reports
#check OwfCommit.PrintedCircuit.Static.Window.Station.Narrow
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.Narrow
#check OwfCommit.PrintedCircuit.Static.Window.Station.RequestBound
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.RequestBound
#check OwfCommit.PrintedCircuit.Static.Window.Station.full
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.full
#check OwfCommit.PrintedCircuit.Static.Window.Station.fullBudget
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.fullBudget
#check OwfCommit.PrintedCircuit.Static.Window.Station.fullBudget_poly
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.fullBudget_poly
#check OwfCommit.PrintedCircuit.Static.Window.Station.fullCharge_le
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.fullCharge_le
#check OwfCommit.PrintedCircuit.Static.Window.Station.fullChargeable
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.fullChargeable
#check OwfCommit.PrintedCircuit.Static.Window.Station.fullCost
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.fullCost
#check OwfCommit.PrintedCircuit.Static.Window.Station.fullExtra
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.fullExtra
#check OwfCommit.PrintedCircuit.Static.Window.Station.fullLimit
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.fullLimit
#check OwfCommit.PrintedCircuit.Static.Window.Station.fullLimit_poly
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.fullLimit_poly
#check OwfCommit.PrintedCircuit.Static.Window.Station.fullPrintCost
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.fullPrintCost
#check OwfCommit.PrintedCircuit.Static.Window.Station.fullSum_le
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.fullSum_le
#check OwfCommit.PrintedCircuit.Static.Window.Station.full_experiments
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.full_experiments
#check OwfCommit.PrintedCircuit.Static.Window.Station.full_generated
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.full_generated
#check OwfCommit.PrintedCircuit.Static.Window.Station.full_histories
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.full_histories
#check OwfCommit.PrintedCircuit.Static.Window.Station.finite_of_full_reader
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.finite_of_full_reader
#check OwfCommit.PrintedCircuit.Static.Window.Station.full_memory
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.full_memory
#check OwfCommit.PrintedCircuit.Static.Window.Station.full_reader_of_finite
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.full_reader_of_finite
#check OwfCommit.PrintedCircuit.Static.Window.Station.full_sound_iff
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.full_sound_iff
#check OwfCommit.PrintedCircuit.Static.Window.Station.full_support
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.full_support
#check OwfCommit.PrintedCircuit.Static.Window.Station.full_worst
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.full_worst
#check OwfCommit.PrintedCircuit.Static.Window.Station.journey
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.journey
#check OwfCommit.PrintedCircuit.Static.Window.Station.journey_paths
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.journey_paths
#check OwfCommit.PrintedCircuit.Static.Window.Station.mask
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.mask
#check OwfCommit.PrintedCircuit.Static.Window.Station.mask_full
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.mask_full
#check OwfCommit.PrintedCircuit.Static.Window.Station.replace
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.replace
#check OwfCommit.PrintedCircuit.Static.Window.Station.request_bound
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.request_bound
#check OwfCommit.PrintedCircuit.Static.Window.Station.widen
#print axioms OwfCommit.PrintedCircuit.Static.Window.Station.widen
#check OwfCommit.PrintedCircuit.Static.Window.common_bound
#print axioms OwfCommit.PrintedCircuit.Static.Window.common_bound
#check OwfCommit.PrintedCircuit.Static.Window.fullGames
#print axioms OwfCommit.PrintedCircuit.Static.Window.fullGames
#check OwfCommit.PrintedCircuit.Static.Window.full_agreement
#print axioms OwfCommit.PrintedCircuit.Static.Window.full_agreement
#check OwfCommit.PrintedCircuit.Static.Window.full_argument
#print axioms OwfCommit.PrintedCircuit.Static.Window.full_argument
#check OwfCommit.PrintedCircuit.Static.Window.full_commitment
#print axioms OwfCommit.PrintedCircuit.Static.Window.full_commitment
#check OwfCommit.PrintedCircuit.Static.Window.full_protocol
#print axioms OwfCommit.PrintedCircuit.Static.Window.full_protocol
#check OwfCommit.PrintedCircuit.Static.Window.live_congr
#print axioms OwfCommit.PrintedCircuit.Static.Window.live_congr
#check OwfCommit.PrintedCircuit.Static.Window.publish_open
#print axioms OwfCommit.PrintedCircuit.Static.Window.publish_open
#check OwfCommit.PrintedCircuit.Static.Window.reached_mono
#print axioms OwfCommit.PrintedCircuit.Static.Window.reached_mono
#check OwfCommit.PrintedCircuit.Static.Window.reached_unstopped
#print axioms OwfCommit.PrintedCircuit.Static.Window.reached_unstopped
#check OwfCommit.PrintedCircuit.Static.Window.responses
#print axioms OwfCommit.PrintedCircuit.Static.Window.responses
#check OwfCommit.PrintedCircuit.Static.Window.sameOpening_live
#print axioms OwfCommit.PrintedCircuit.Static.Window.sameOpening_live
#check OwfCommit.CircuitTheorems.Argument.both_readers
#print axioms OwfCommit.CircuitTheorems.Argument.both_readers
#check OwfCommit.CircuitTheorems.SecurityForBothReaders
#print axioms OwfCommit.CircuitTheorems.SecurityForBothReaders
#check OwfCommit.CircuitTheorems.Result.precomputed_verifier_and_both_readers
#print axioms OwfCommit.CircuitTheorems.Result.precomputed_verifier_and_both_readers
