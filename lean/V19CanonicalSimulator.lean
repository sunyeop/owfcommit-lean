import V19GeneratedSimulator
import V19CanonicalPhaseWords

/-! Recognize the canonical phase instructions in the finite generator's output.
The physical register begins in canonical coordinates. -/
namespace OwfCommit.V19CanonicalSimulator
open ClassicalInteraction GuessCircuitCost SimulatorCost VerifiedSimulation
open V19GateStream V19FiniteFlagPhase V19GeneratedSimulator V19SZKApproximateSimulator
set_option quotPrecheck false
set_option maxHeartbeats 700000

/-- Check the decoded width and both phase words by comparing their raw wire addresses. -/
def checkPhases (b : Block) (q : ℕ) (matchOps zeroOps : List V19FiniteGateSet.RawStep) : Bool :=
  decide (b.qubits = q ∧ b.raw.matchPhase = matchOps ∧ b.raw.zeroPhase = zeroOps)

theorem matches_width {b q M Z} (h : checkPhases b q M Z = true) : b.qubits = q := (of_decide_eq_true h).1

open private OwfCommit.V19GateStream.validate_word_raw from V19GateStream

private theorem recoverWord {q} {A B : WireWord q} {raw : List V19FiniteGateSet.RawStep}
    (same : A.map rawStep = raw) (decoded : raw.mapM (V19FiniteGateSet.decodeStep q) = some B) : A = B := by
  rw [← same,OwfCommit.V19GateStream.validate_word_raw] at decoded
  exact Option.some.inj decoded

theorem matches_phases {d q} {C : RewindCircuit.Circuit d} {M Z : WireWord q} {m z}
    (b : Block) (h : checkPhases b q m z = true) (fit : d*C.workspace ≤ 2^q)
    (matchRead : m.mapM (V19FiniteGateSet.decodeStep q) = some M)
    (zeroRead : z.mapM (V19FiniteGateSet.decodeStep q) = some Z)
    (known : Phases C (V19QubitSubspace.inclusion fit) M Z) :
    Phases C (V19QubitSubspace.inclusion ((matches_width h).symm ▸ fit)) b.matchPhase b.zeroPhase := by
  obtain ⟨width,hM,hZ⟩ := of_decide_eq_true h
  subst q
  have eqM : b.matchPhase = _ := recoverWord hM matchRead
  have eqZ : b.zeroPhase = _ := recoverWord hZ zeroRead
  rw [eqM,eqZ]
  exact known

noncomputable section
variable {A : NativePrograms} {G : GateSet} {P : BitProtocol} (S : V19SZKForwardBackend.Canonical A G P)
open V19CanonicalPhaseWords

/-- The emitted phase lists can be checked as ordinary finite strings of instructions.
The bound on the forward circuit is the only approximation obligation. -/
structure Registration where
  compiler : A.Verifier → V19RoundGenerator.Compiler
  format : ∀ V J, checkPhases ((compiler V).result J).block (Nat.clog 2 J.d + bits S V J + 2)
    (matchRaw (Nat.clog 2 J.d) (bits S V J) (bits_pos S V J))
    (zeroRaw (Nat.clog 2 J.d) (bits S V J)) = true
  forward : ∀ V J, V19RewindSubspaceError.error
    (V19QubitSubspace.inclusion ((matches_width (format V J)).symm ▸ fits S V J))
    ((compiler V).result J).block.forward (S.backend.code V J).dilation ≤ (1/2 : ℝ)^J.n / 6

variable {S} in
def Registration.implementation (T : Registration S) : Implementation S.backend where
  compiler := T.compiler
  layout _ := .canonical
  fits V J := (matches_width (T.format V J)).symm ▸ fits S V J
  phases V J := by
    simp only [V19GeneratedLayout.Layout.inclusion_canonical]
    exact matches_phases ((T.compiler V).result J).block (T.format V J) (fits S V J)
      (decode_matchRaw ..) (decode_zeroRaw ..) (phases S V J)
  forward V J := by
    simp only [V19GeneratedLayout.Layout.inclusion_canonical]
    exact T.forward V J

end

end OwfCommit.V19CanonicalSimulator
