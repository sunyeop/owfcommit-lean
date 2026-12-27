import OwfCommit.Circuits.PrivateRegisters.Physical

/-!
# Transcript simulation for every finite private dimension

The private dimension is a public binary input. The same classical selector
works for every verifier, protocol, reduction and security parameter. The
active branch handles qubit registers. In all other dimensions the verifier
is idle and the supplied register is preserved.
-/
namespace OwfCommit.PrivateDimension

open ArgumentReduction
open TranscriptCircuit (Subject Simulator)
open TranscriptBuffer (Processor)
open scoped ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 710000
set_option maxRecDepth 3200

variable {H : Processor}

/--
Extend the recorder for qubit registers to both branches of the selector.
The requirements include uniform generation, decoding, polynomial running
time and security for each reduction.
-/
structure Complete (C : Selector) (P : BitProtocol) (S : Simulator H) : Prop where
  binary : TranscriptCircuit.Complete P S
  circuits : ∀ A d, FrontierCircuit.Simulation.Generated (S.algorithm (chosen A C d))
  time : ∀ {K R} (D : WitnessPreservingReduction K R),
    SourceSimulator.Polynomial (id : Subject → Subject)
      (fun A => PrivateDimension.time D S A C)
  read : ∀ {K R} (D : WitnessPreservingReduction K R) A n x d,
    Reads D S A C n x d (plan D S A n x d) (chosen A C d) (dimension C d)
  accuracy : ∀ {K R} (D : WitnessPreservingReduction K R), Secure D S P

/--
Any correct selector and complete qubit recorder give the full
finite-dimensional guarantee under the verifier's idle convention.
-/
theorem complete (C : Selector) {P : BitProtocol} {S : Simulator H}
    (h : TranscriptCircuit.Complete P S) : Complete C P S where
  binary := h
  circuits A d := generated S A C d
  time D := polynomial D S C
  read D A n x d := reads D S A C n x d
  accuracy D := secure D S P (h.secure D)

theorem complete_iff (C : Selector) (P : BitProtocol) (S : Simulator H) :
    Complete C P S ↔ TranscriptCircuit.Complete P S :=
  ⟨Complete.binary,complete C⟩

end
end OwfCommit.PrivateDimension
