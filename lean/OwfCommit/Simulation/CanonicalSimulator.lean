import OwfCommit.Arguments.Verifiers.GeneratedSimulator
import OwfCommit.Circuits.Gates.CanonicalPhaseWords

/-!
# Checking the two phase operations in a generated simulator

The parser compares the physical wire addresses of the phase instructions with the
canonical lists. An approximation bound for the forward circuit then suffices to analyze
the rewind.
-/
namespace OwfCommit.CanonicalSimulator
open ClassicalInteraction GuessCircuitCost SimulatorCost VerifiedSimulation
open GateStream FiniteFlagPhase GeneratedSimulator SZKApproximateSimulator
set_option quotPrecheck false
set_option maxHeartbeats 700000

/-- Check the decoded width and both phase words by comparing their raw wire addresses. -/
def checkPhases (b : Block) (q : ℕ) (matchOps zeroOps : List FiniteGateSet.RawStep) : Bool :=
  decide (b.qubits = q ∧ b.raw.matchPhase = matchOps ∧ b.raw.zeroPhase = zeroOps)

theorem matches_width {b q M Z} (h : checkPhases b q M Z = true) : b.qubits = q := (of_decide_eq_true h).1

open private OwfCommit.GateStream.validate_word_raw from OwfCommit.Circuits.Gates.GateStream

private theorem recoverWord {q} {A B : WireWord q} {raw : List FiniteGateSet.RawStep}
    (same : A.map rawStep = raw) (decoded : raw.mapM (FiniteGateSet.decodeStep q) = some B) : A = B := by
  rw [← same,OwfCommit.GateStream.validate_word_raw] at decoded
  exact Option.some.inj decoded

theorem matches_phases {d q} {C : RewindCircuit.Circuit d} {M Z : WireWord q} {m z}
    (b : Block) (h : checkPhases b q m z = true) (fit : d*C.workspace ≤ 2^q)
    (matchRead : m.mapM (FiniteGateSet.decodeStep q) = some M)
    (zeroRead : z.mapM (FiniteGateSet.decodeStep q) = some Z)
    (known : Phases C (QubitSubspace.inclusion fit) M Z) :
    Phases C (QubitSubspace.inclusion ((matches_width h).symm ▸ fit)) b.matchPhase b.zeroPhase := by
  obtain ⟨width,hM,hZ⟩ := of_decide_eq_true h
  subst q
  have eqM : b.matchPhase = _ := recoverWord hM matchRead
  have eqZ : b.zeroPhase = _ := recoverWord hZ zeroRead
  rw [eqM,eqZ]
  exact known

noncomputable section
variable {A : NativePrograms} {G : GateSet} {P : BitProtocol} (S : SZKForwardBackend.Canonical A G P)
open CanonicalPhaseWords

/-- For each verifier the compiler emits blocks with the prescribed width and phase words.
Bound the forward error on the embedded subspace. -/
structure Registration where
  compiler : A.Verifier → RoundGenerator.Compiler
  format : ∀ V J, checkPhases ((compiler V).result J).block (Nat.clog 2 J.d + bits S V J + 2)
    (matchRaw (Nat.clog 2 J.d) (bits S V J) (bits_pos S V J))
    (zeroRaw (Nat.clog 2 J.d) (bits S V J)) = true
  forward : ∀ V J, RewindSubspaceError.error
    (QubitSubspace.inclusion ((matches_width (format V J)).symm ▸ fits S V J))
    ((compiler V).result J).block.forward (S.backend.code V J).dilation ≤ (1/2 : ℝ)^J.n / 6

variable {S} in
/-- Recover the simulator implementation from the checked phase words and forward error
bound. -/
def Registration.implementation (T : Registration S) : Implementation S.backend where
  compiler := T.compiler
  layout _ := .canonical
  fits V J := (matches_width (T.format V J)).symm ▸ fits S V J
  phases V J := by
    simp only [GeneratedLayout.Layout.inclusion_canonical]
    exact matches_phases ((T.compiler V).result J).block (T.format V J) (fits S V J)
      (decode_matchRaw ..) (decode_zeroRaw ..) (phases S V J)
  forward V J := by
    simp only [GeneratedLayout.Layout.inclusion_canonical]
    exact T.forward V J

end

end OwfCommit.CanonicalSimulator
