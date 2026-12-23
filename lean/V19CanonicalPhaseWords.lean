import V19CanonicalFlagCoordinates
import V19GeneratedSimulator
import V19SZKForwardBackend

/-! The padded canonical tape circuit already stores its matching bit in
the workspace. The two leading clean physical qubits allow an exact phase
on the all-zero workspace, without computing any extra match flag. -/
namespace OwfCommit.V19CanonicalPhaseWords

open ClassicalInteraction GuessCircuitCost Matrix RewindCircuit SimulatorCost VerifiedSimulation
open V19CanonicalFlagCoordinates V19FiniteFlagPhase V19FiniteGateSet V19SZKPhaseLayout

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- The match flag is the first workspace bit, after the two clean bits
and the private register. -/
def matchAddress (p t : ℕ) (positive : 0 < t) : Fin (p+t+2) := workBit p t ⟨0,positive⟩

@[simp] theorem matchAddress_val (p t : ℕ) (positive : 0 < t) :
    (matchAddress p t positive).val = p+2 := by rfl

def matchWord (p t : ℕ) (positive : 0 < t) : WireWord (p+t+2) := mark (matchAddress p t positive)

def matchRaw (p t : ℕ) (positive : 0 < t) : List RawStep := markRaw (matchAddress p t positive)

def zeroRaw (p t : ℕ) : List RawStep :=
  zeroWorkspaceRaw (workspaceControls p t) (cleanBit p t) (spareBit p t) (controls_nodup p t)

/-- Decode the explicit data-only gate list for the reversible comparison. -/
def zeroWord (p t : ℕ) : WireWord (p+t+2) :=
  ((zeroRaw p t).mapM (decodeStep (p+t+2))).get (by simp [zeroRaw])

theorem zeroWord_eq (p t : ℕ) : zeroWord p t =
    zeroWorkspace (workspaceControls p t) (cleanBit p t) (spareBit p t) (controls_nodup p t) := by
  simp [zeroWord,zeroRaw]

@[simp] theorem decode_matchRaw (p t : ℕ) (positive : 0 < t) :
    (matchRaw p t positive).mapM (decodeStep (p+t+2)) = some (matchWord p t positive) :=
  decode_markRaw _

@[simp] theorem decode_zeroRaw (p t : ℕ) :
    (zeroRaw p t).mapM (decodeStep (p+t+2)) = some (zeroWord p t) := by
  rw [zeroWord_eq]
  exact decode_zeroWorkspaceRaw ..

@[simp] theorem matchWord_length (p t : ℕ) (positive : 0 < t) : (matchWord p t positive).length = 2 := rfl

theorem zeroWord_length (p t : ℕ) : (zeroWord p t).length ≤ 2*(t+(t+1)^3)+2 := by
  simpa [zeroWord_eq,workspaceControls] using
    zeroWorkspace_length (workspaceControls p t) (cleanBit p t) (spareBit p t) (controls_nodup p t)

noncomputable section

private theorem active_address {d p t : ℕ} (fit : d ≤ 2^p) (i : Fin (2^(p+t+2))) (j : Fin (d*2^t))
    (active : V19QubitSubspace.inclusion (capacity fit t) i j ≠ 0) : i = address fit j := by
  apply Fin.ext
  change i.val = j.val
  by_contra missed
  exact active (by simp [V19QubitSubspace.entry,missed])

private theorem workspaceZeros {d p t : ℕ} (fit : d ≤ 2^p) (j : Fin (d*2^t)) :
    (workspaceControls p t).all (fun k => !(V19FiniteGateSet.basis (p+t+2)).symm (address fit j) k) =
      decide (((finProdFinEquiv (m := d) (n := 2^t)).symm j).2 = PermutationDecoder.binary t (fun _ => false)) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro all
    apply (PermutationDecoder.binary t).symm.injective
    rw [Equiv.symm_apply_apply]
    funext k
    have selected := all (workBit p t k) (List.mem_map.mpr ⟨k,List.mem_finRange k,rfl⟩)
    rw [workBit_eq fit j k] at selected
    simpa using selected
  · intro zero k selected
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp selected
    rw [workBit_eq fit j r,zero,Equiv.symm_apply_apply]
    rfl

theorem paddedFit {d p : ℕ} (I : Instrument Bool d) (fit : d ≤ 2^p) :
    d*(padded I).workspace ≤ 2^(p + width I + 2) := capacity fit (width I)

/-- Both leading registers remain clean on every column of the canonical
inclusion. One is the comparison target, and the other is the borrowed bit. -/
theorem cleanAncillas {d p : ℕ} (I : Instrument Bool d) (fit : d ≤ 2^p)
    (i : Fin (2^(p+width I+2))) (j : Fin (d*(padded I).workspace))
    (active : V19QubitSubspace.inclusion (paddedFit I fit) i j ≠ 0) :
    (V19FiniteGateSet.basis (p+width I+2)).symm i (cleanBit p (width I)) = false ∧
      (V19FiniteGateSet.basis (p+width I+2)).symm i (spareBit p (width I)) = false := by
  rw [active_address fit i j active]
  exact ⟨cleanBit_eq fit j,spareBit_eq fit j⟩

/-- The addressed T pair and reversible comparison implement the two
logical phases for the padded record layout, independent of its forward unitary. -/
theorem phasesPadded {d p : ℕ} (I : Instrument Bool d) (fit : d ≤ 2^p)
    (U : unitaryGroup (Fin (d*(padded I).workspace)) ℂ) :
    V19GeneratedSimulator.Phases ((padded I).circuit U) (V19QubitSubspace.inclusion (paddedFit I fit))
      (matchWord p (width I) (Nat.zero_lt_succ _)) (zeroWord p (width I)) := by
  rw [zeroWord_eq]
  refine V19GeneratedSimulator.Phases.compare (matchAddress p (width I) (Nat.zero_lt_succ _))
    (cleanBit p (width I)) (spareBit p (width I)) (workspaceControls p (width I)) (controls_nodup p (width I))
    ?_ (fun i j active => (cleanAncillas I fit i j active).1) ?_
  · intro i j active
    rw [active_address fit i j active]
    exact workBit_eq fit j (matchWire I)
  · intro i j active
    rw [active_address fit i j active]
    exact workspaceZeros fit j

open private OwfCommit.GuessCircuitCost.Backend.physical_eq
  OwfCommit.GuessCircuitCost.Backend.unitary from GuessCircuitCost

section Canonical

variable {A : NativePrograms} {G : GateSet} {P : BitProtocol}
attribute [local irreducible] V19SZKSimulatorDilation.tapeInstrument

abbrev bits (_S : V19SZKForwardBackend.Canonical A G P) (V : A.Verifier) (J : Round) : ℕ :=
  width (V19SZKSimulatorDilation.tapeInstrument (P := P) V J)

theorem bits_pos (S : V19SZKForwardBackend.Canonical A G P) (V : A.Verifier) (J : Round) :
    0 < bits S V J := Nat.zero_lt_succ _

theorem workspace_eq (S : V19SZKForwardBackend.Canonical A G P) (V : A.Verifier) (J : Round) :
    (V19UniformRewind.idealCircuit S.backend V J).workspace = 2^(bits S V J) := by
  change (S.backend.faithfulDilation.round V P J.n J.h J.graph J.d J.i).workspace = _
  rw [OwfCommit.GuessCircuitCost.Backend.physical_eq S.backend V J]
  rfl

theorem fitsWith (S : V19SZKForwardBackend.Canonical A G P) (V : A.Verifier) (J : Round) {p : ℕ}
    (fit : J.d ≤ 2^p) : V19UniformRewind.dimension S.backend V J ≤ 2^(p + bits S V J + 2) := by
  unfold V19UniformRewind.dimension
  rw [workspace_eq]
  exact capacity fit (bits S V J)

theorem fits (S : V19SZKForwardBackend.Canonical A G P) (V : A.Verifier) (J : Round) :
    V19UniformRewind.dimension S.backend V J ≤ 2^(Nat.clog 2 J.d + bits S V J + 2) :=
  fitsWith S V J (Nat.le_pow_clog Nat.one_lt_two _)

private theorem transport {d q : ℕ} {C D : Circuit d} (same : C = D)
    {f : d*C.workspace ≤ 2^q} {g : d*D.workspace ≤ 2^q} {M Z : WireWord q}
    (phase : V19GeneratedSimulator.Phases C (V19QubitSubspace.inclusion f) M Z) :
    V19GeneratedSimulator.Phases D (V19QubitSubspace.inclusion g) M Z := by
  subst D
  exact phase

/-- The actual canonical backend's padded ideal circuit satisfies the phase
certificate directly, with the identity physical allocation. -/
theorem phasesWith (S : V19SZKForwardBackend.Canonical A G P) (V : A.Verifier) (J : Round) {p : ℕ}
    (fit : J.d ≤ 2^p) :
    V19GeneratedSimulator.Phases (V19UniformRewind.idealCircuit S.backend V J)
      (V19QubitSubspace.inclusion (fitsWith S V J fit))
      (matchWord p (bits S V J) (bits_pos S V J)) (zeroWord p (bits S V J)) := by
  have actual := phasesPadded (V19SZKSimulatorDilation.tapeInstrument (P := P) V J) fit
    (OwfCommit.GuessCircuitCost.Backend.unitary S.backend V J)
  exact transport (OwfCommit.GuessCircuitCost.Backend.physical_eq S.backend V J).symm actual

theorem phases (S : V19SZKForwardBackend.Canonical A G P) (V : A.Verifier) (J : Round) :
    V19GeneratedSimulator.Phases (V19UniformRewind.idealCircuit S.backend V J)
      (V19QubitSubspace.inclusion (fits S V J))
      (matchWord (Nat.clog 2 J.d) (bits S V J) (bits_pos S V J))
      (zeroWord (Nat.clog 2 J.d) (bits S V J)) :=
  phasesWith S V J (Nat.le_pow_clog Nat.one_lt_two _)

end Canonical
end
end OwfCommit.V19CanonicalPhaseWords
