import V19Theorems
import V19LengthProofTarget
import V19CoherentProofNormalized
import V19DecodeProofEndpoint
import V19RejectProofEndpoint
import V19LengthProofEndpoint
import V19PadProofEndpoint
import V19RankProofEndpoint
import V19HonestProofEndpoint
import V19HonestProofMachines
import V19HonestProofTreeSender
import V19HonestProofInterpreter
import V19HonestProofReceiver
import V19HonestProofProgress
import V19HonestProofVerifier
import V19HonestProofVerify
import V19HonestProofLocal
import V19HonestProofCodec
import V19HonestProofPublic
import V19HonestProofPrimitives
import V19HonestProofPrograms
import V19HonestProofToeplitz
import V19HonestProofImage
import V19HashProofEndpoint
import V19CircuitProofNative
import V19CheckedArgument
import V19RoutineProofWidth
import V19BoundProofTrace
import V19OpeningProofController
import V19AverageProofWidth
import V19PaddedExecution
import V19AverageProofMass
import V19OpeningTerminalFrontEnd

/-! Review the types of the conclusions separately from their axiom lists.
The declarations below are printed from the compiled environment. -/
open OwfCommit
set_option pp.proofs false

-- Check the final implications in fixed models.
#check V19Theorems.main
#print axioms V19Theorems.main
#check V19Theorems.commitment
#check V19Theorems.argument
#check V19Theorems.both
#check V19Theorems.strings
#check V19Theorems.polynomial_strings
#check V19String.polynomial_length
#print axioms V19Theorems.polynomial_strings
#print axioms V19String.polynomial_length
#check V19Theorems.readouts
#print axioms V19Theorems.readouts
#check V19Theorems.of_evaluator
#check V19Theorems.existence_iff
#print axioms V19Theorems.commitment
#print axioms V19Theorems.argument
#print axioms V19Theorems.both
#print axioms V19Theorems.strings
#print axioms V19Theorems.of_evaluator
#print axioms V19Theorems.existence_iff

-- The string sender, the opening test and the uniform single-bit reduction.
#print V19String.Generated
#print V19String.Efficient
#print V19String.Correct
#print V19StringHiding.Hiding
#print V19String.Binding
#print V19String.Uniform
#check V19String.compile
#check V19String.realized_gap
#check V19String.reduction
#check V19String.sequential
#check V19String.empty_gap
#check V19String.padding_bounds
#print axioms V19String.compile
#print axioms V19String.reduction

-- Classical fields and arbitrary readouts of the retained verifier state.
#print V19Retained.Readouts
#print V19Retained.Argument
#check V19Retained.record_entry
#check V19Retained.discard_record
#check V19Retained.classical_distance
#print axioms V19Retained.classical_distance
#print axioms V19Retained.record_entry
#print axioms V19Retained.discard_record

-- Inspect what the security and verification hypotheses actually quantify.
#print MainClaim
#print IsPostQuantumOWF
#print V19FixedExecution.sender
#print V19FixedExecution.execution
#print V19HonestProofTiming.Efficient
#print V19MachineNP.Verifier
#print V19MachineNP.IsNP
#print V19NP.Verifier
#print V19NP.Uniform
#check V19MachineNP.equivalent
#check V19NP.reduction
#check V19NP.compiler
#print axioms V19MachineNP.equivalent
#print axioms V19NP.reduction
#print V19Main.Argument
#check V19Complete.wire
#check V19Complete.commitment
#check V19Complete.hamiltonian
#check V19ConstructProofResponses.responses
#check V19Complete.experiments
#check V19FixedExecutionRun.score

-- Intermediate interfaces used to audit the construction.
#check V19CheckedCommitment.commitment
#check V19CheckedArgument.argument
#print V19TrafficArgument.Conclusion

#print V19BoundProofGames.BranchTriangle
#print V19BoundProofScale.Triangle
#check V19BoundProofTail.zero_depth
#check V19BoundProofTrace.two_record_norm
#check V19BoundProofDouble.double_mass
#check V19BoundProofSupport.terminal_zero
#check V19BoundProofEndpoint.conditional_triangle
#check V19BoundProofEndpoint.branch
#check V19BoundProofEndpoint.lower
#check V19BoundProofEndpoint.bound
#print axioms V19BoundProofEndpoint.lower

#print V19CheckedCommitment.Emitters
#print V19UniformInverter.Certificate
#check V19TapeProofProgram.copy_eval
#check V19TapeProofRun.run
#check V19TapeProofWidth.selector_small
#check V19TapeProofClock.simulates
#check V19TapeProofSampling.comparison
#check V19TapeProofClosure.security
#print axioms V19TapeProofClosure.security
#check V19AverageProofWidth.bounded_width_without_taped_program
#check V19PaddedFairTape.run_sample
#check V19PaddedExecution.average
#check V19AverageProofMass.validMass_ge_quarter

#check V19OpeningTerminalFrontEnd.exists_front_without_vertex_decoder
#check V19OpeningProofController.fixed_frame
#print V19OpeningProofHardware.Calls
#check V19OpeningProofHardware.binary_transfer

#print V19MeasuredSimulator.Generated
#check V19StackProofCompose.compose
#check V19PhaseProofTree.gates_eq
#check V19PhaseProofAssemble.uniform
#check V19PhaseProofEndpoint.compiler
#print V19PhaseProofEndpoint.Forward
#check V19PhaseProofEndpoint.charged
#check V19CheckedArgument.argumentFromForward
#print axioms V19CheckedArgument.argumentFromForward
#check V19SimProof.matchedTree_exact
#check V19SimProof.byCalls_iff
#check V19SimProof.byCalls_of_overlap
#check V19SimProof.byCalls_of_execution

#print V19FiniteGateCompiler.Estimates
#check V19EstimateProofRepeat.repeat_tail
#check V19RepairProofCutoff.tail_bound
#check V19RepairProofLoop.restore_bound
#check V19RepairProofObservation.combined_bound
#check V19RepairProofEndpoint.repair
#check V19RepairProofEndpoint.estimates
#print axioms V19RepairProofEndpoint.estimates
#check V19HonestProofWidth.hash_sizes
#check V19HonestProofMaximum.maximum
#check V19HonestProofCalendar.clocks
#check V19HonestProofCalendar.receiver_eq
#print V19HonestProofPrograms.Calendar
#check V19HonestProofPrograms.build
#check V19RoutineProofTotal.machine
#check V19HonestProofBits.shares
#check V19HonestProofToeplitz.node
#check V19HonestProofToeplitz.mask
#check V19HonestProofImage.from_owf
#check V19RoutineProofFields.parse_eq
#check V19RoutineProofHistory.fromList
#check V19RoutineProofFold.fold
#check V19HonestProofBack.solve_cons
#check V19HonestProofLookup.lookup
#print V19HonestProofPrimitives.Ops
#check V19HonestProofPrimitives.build
#check V19HonestProofPrimitives.label
#print axioms V19HonestProofPrimitives.build
#check V19HonestProofInverse.first_iff
#check V19HonestProofInverse.second_iff
#check V19HonestProofAccount.parent_cost
#check V19HonestProofForest.exact_run
#check V19HonestProofExecute.install
#check V19HonestProofParse.traverse
#check V19HonestProofRead.first_parse
#check V19HonestProofRead.second_parse
#check V19HonestProofPublic.first
#check V19HonestProofPublic.second
#check V19HonestProofPublic.images
#check V19HonestProofStamp.first_iff
#check V19HonestProofStamp.second_iff
#check V19HonestProofStampCode.flag
#check V19HonestProofHeaders.parse
#print V19HonestProofCodec.Canonical
#check V19HonestProofCodec.scheduled
#check V19HonestProofDigits.mid_value
#check V19HonestProofBlueprint.build
#check V19HonestProofSetup.scheduled
#check V19HonestProofChecked.checked
#check V19HonestProofRecorded.accepted
#check V19HonestProofDecoder.sound
#check V19HonestProofLocal.accepts
#print axioms V19HonestProofLocal.accepts
#check V19HonestProofSlots.slot
#check V19HonestProofShares.normal
#check V19HonestProofVerify.verify
#check V19HonestProofStop.valid
#check V19HonestProofStop.verify
#print V19HonestProofWire.RunsOn
#print V19HonestProofWire.Verifies
#check V19HonestProofVerifier.verifier
#print axioms V19HonestProofVerifier.verifier
#check V19HonestProofPlan.generated
#check V19HonestProofReplyWire.reply
#print V19HonestProofWire.Replies
#check V19HonestProofReceiver.receiver
#print axioms V19HonestProofReceiver.receiver
#check V19HonestProofProgress.step
#check V19HonestProofProcess.run
#check V19HonestProofSpace.prefix_cost
#check V19HonestProofInterpreter.send
#check V19HonestProofInterpreter.completion
#print axioms V19HonestProofInterpreter.execute
#print axioms V19HonestProofTreeSender.open₂
#print axioms V19HonestProofMachines.machines
#print axioms V19HonestProofEndpoint.commitment
#print axioms V19RankProofEndpoint.argument
#print axioms V19PadProofEndpoint.argument
#print axioms V19LengthProofEndpoint.length_preserving
#print axioms V19RejectProofEndpoint.argument
#print axioms V19DecodeProofEndpoint.controller
#check V19CoherentProofCore.exactBranch
#print axioms V19CoherentProofCore.exactBranch
#check V19CoherentProofNormalized.simulator
#print axioms V19CoherentProofNormalized.simulator
#check V19CoherentProofNormalized.argument
#print axioms V19CoherentProofNormalized.argument
#check V19DecodeProofEndpoint.controller
#check V19RejectProofEndpoint.argument
#check V19LengthProofEndpoint.length_preserving
#check V19PadProofEndpoint.argument
#check V19RankProofEndpoint.argument
#check V19PadProofNormalize.exists_total
#print V19LengthProofEndpoint.Instance
#check V19LengthProofGame.reduction
#print axioms V19LengthProofGame.reduction
#check V19LengthProofTarget.target
#print axioms V19LengthProofTarget.target
#print axioms V19PadProofNormalize.exists_total
#check V19PadProofEndpoint.honest
#print axioms V19PadProofEndpoint.honest
#check V19PadProofEndpoint.commitment
#print axioms V19PadProofEndpoint.commitment
#check V19HonestProofEndpoint.commitment
#check V19HonestProofMachines.machines
#check V19HonestProofTreeSender.open₂
#print axioms V19HonestProofRead.first_parse
#print axioms V19HonestProofRead.second_parse
#print axioms V19HonestProofImage.from_owf
#print axioms V19HonestProofPrograms.build
#check V19RoutineProofInvoke.computes
#check V19RoutineProofLoop.iterate
#check V19RoutineProofWidth.uniform
#print axioms V19RoutineProofWidth.uniform
#check V19CircuitProofXor.run_reference_entry
#check V19CircuitProofXor.resources
#check V19CircuitProofSchedule.encoding
#check V19CircuitProofEmit.uniform
#check V19CircuitProofNative.of_owf
#print axioms V19CircuitProofNative.of_owf
#print V19IndexedWireHash.Code
#check V19HashProofMachine.uniform
#check V19HashProofCoherent.honest
#check V19HashProofEndpoint.uniform
#check V19HashProofEndpoint.decoded
#check V19HashProofEndpoint.coherent
#print axioms V19HashProofEndpoint.coherent
#print V19NativePreparedCommitment.InterpreterTarget
#print NativeTargetHash.ClassicalTargetReduction
#print axioms V19CheckedCommitment.commitment
#print axioms V19CheckedArgument.argument
