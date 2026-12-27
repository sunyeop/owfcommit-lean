import OwfCommit.Recording.Roots.CommonRootReachSource
import OwfCommit.Recording.HeavySources.CyclicOperations
import OwfCommit.Recording.Estimates.UniformEstimateRepair

/-! The original coarse read is a projection on the full initialized
workspace. Its compression is the effect of the actual source program.
The reverse step requires a separate sector identity. -/
namespace OwfCommit.RootLookaheadSector

open Matrix ClassicalInteraction NativeSenderOpening ProverInstruments
open SourceRootReadout RecorderInstrument SourceStopExecution SourceStopExecution.Recorder
open PublicHashKey HeavyValidOpenings
open scoped Classical
noncomputable section

open private OwfCommit.GroupedRepair.select from OwfCommit.Recording.GroupedRepair
open private OwfCommit.HeavyCommonWorkspace.sum_extra from OwfCommit.Recording.HeavySources.CommonWorkspace

section Compression

variable {X Z : Type} [Fintype X] [DecidableEq Z] {m : ℕ}

/-- Compress the actual grouped projector onto the blank source work
register. The decoder is also defined on the blank environmental label. -/
theorem compressed (J : Instrument X m) (decode : Option X → Z) (z : Z) :
    (TrialDilation.init J)ᴴ *
      (GroupedRepair.projector (TrialDilation.forward J)
        (decode ∘ TrialDilation.readLabel J) z * TrialDilation.init J) =
      ∑ x, if decode (some x) = z then TrialDilation.effect J x else 0 := by
  let pick := fun x => decide (decode (some x) = z)
  have read : OwfCommit.GroupedRepair.select (decode ∘ TrialDilation.readLabel J) z *
        InstrumentDilation.embed J = TrialDilation.projector J pick * InstrumentDilation.embed J := by
    ext a b : 1
    obtain ⟨⟨u,r⟩,rfl⟩ := (InstrumentDilation.coordinate J).surjective a
    cases r <;>
      simp [OwfCommit.GroupedRepair.select,TrialDilation.projector,EdgeDephasing.selectionProjector,
        Matrix.diagonal_mul,TrialDilation.readLabel,pick]
  calc
    _ = (InstrumentDilation.embed J)ᴴ *
        (OwfCommit.GroupedRepair.select (decode ∘ TrialDilation.readLabel J) z *
          InstrumentDilation.embed J) := by
      rw [← TrialDilation.forward_initialized J]
      simp only [GroupedRepair.projector, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by
      rw [read,TrialDilation.compress_projector]
      simp only [pick,decide_eq_true_eq]

/-- Common branch padding contributes zero even to the full input effect. -/
theorem padded_effect {P : Type} [Fintype P] (family : P → Instrument X m) (p : P) (x : X) :
    TrialDilation.effect (HeavyCommonWorkspace.atPrefix family p) x =
      TrialDilation.effect (family p) x := by
  exact OwfCommit.HeavyCommonWorkspace.sum_extra (family p) (HeavyCommonWorkspace.common family)
    (HeavyCommonWorkspace.rank_le family p) x (fun K => Kᴴ*K) (by simp)

end Compression

section Native

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (n b : ℕ) {padded : ℕ}

private abbrev Seed := Fin (2^TreeSourceExtraction.fingerprintBits (d n) b)
private abbrev Coarse := Record (ProtectedMiss.indicesAt n) (2^b)
private abbrev Label := HeavyFreshTrial.Opened I f n

/-- This is the physical acceptance check, site/tag and seeded fingerprint
in a bin of the source recorder. A padded site always reports failure. -/
def decode (c : Fin padded) (g : Seed (d := d) n b) (x : Option (Label I f n)) : Coarse n b :=
  if h : c.val < ProtectedMiss.sitesAt I f n then
    if accepted I f n x.join then
      some (index I f n x.join ⟨c.val,h⟩,
        LoggedFingerprint.fingerprint (d n) b g (image I f n x.join ⟨c.val,h⟩))
    else none
  else none

variable (C : Circuit) (J : Instrument (Label I f n) C.memory) {estimates : ℕ}
  (repair : HeavyCyclicOperations.Repair (d := d) n b (padded := padded) (estimates := estimates)
    (C.memory * InstrumentDilation.workspace J))

local notation "R" => (HeavyCyclicOperations.single I f C n b J repair)

theorem single_read (c : Fin padded) (g : Seed (d := d) n b) :
    Operations.read R c g = decode I f n b c g ∘ TrialDilation.readLabel J := rfl

set_option maxHeartbeats 800000 in
/-- The actual source pullback, on an initialized active source slot,
compresses to a sum over exactly the coarse fingerprint's report fiber. -/
theorem single_compressed (c : Fin padded) (g : Seed (d := d) n b) (z : Coarse n b) :
    (TrialDilation.init J)ᴴ *
      (CommonRootReachSource.pullback R c g z * TrialDilation.init J) =
      ∑ x, if decode I f n b c g (some x) = z then TrialDilation.effect J x else 0 := by
  change (TrialDilation.init J)ᴴ *
    (GroupedRepair.projector (TrialDilation.forward J) (Operations.read R c g) z *
      TrialDilation.init J) = _
  rw [single_read I f n b C J repair]
  exact compressed J (decode I f n b c g) z

variable {P : Type} [Fintype P] (family : P → Instrument (Label I f n) C.memory) (p : P)

/-- In the actual common source bank the initialized coarse effect is
already the effect of the selected unpadded continuation. -/
theorem single_common_compressed
    (repair : HeavyCyclicOperations.Repair (d := d) n b (padded := padded) (estimates := estimates)
      (C.memory * InstrumentDilation.workspace (HeavyCommonWorkspace.atPrefix family p)))
    (c : Fin padded) (g : Seed (d := d) n b) (z : Coarse n b) :
    let J := HeavyCommonWorkspace.atPrefix family p
    let run := HeavyCyclicOperations.single I f C n b J repair
    (TrialDilation.init J)ᴴ *
      (CommonRootReachSource.pullback run c g z * TrialDilation.init J) =
      ∑ x, if decode I f n b c g (some x) = z then TrialDilation.effect (family p) x else 0 := by
  dsimp only
  rw [single_compressed I f n b C _ repair]
  simp only [padded_effect]

end Native

section Reverse

variable {sites padded m estimates seeds indices fingerprints : ℕ} {Image : Type}

/-- A padded site has constant coarse read on the entire physical
workspace, and so its pullback preserves every inner root sector. -/
theorem padded_pullback (R : Operations sites padded m estimates seeds indices fingerprints Image)
    (c : Fin padded) (g : Fin seeds) (z : Record indices fingerprints) (pad : ¬ c.val < sites) :
    CommonRootReachSource.pullback R c g z = if z = none then 1 else 0 := by
  change GroupedRepair.projector R.lookahead (R.read c g) z = _
  have read : R.read c g = fun _ => none := by
    funext j
    simp [Operations.read,pad]
  rw [read]
  cases z with
  | none =>
    simp only [GroupedRepair.projector,OwfCommit.GroupedRepair.select,ite_true,Matrix.diagonal_one,
      Matrix.mul_one]
    exact Unitary.coe_star_mul_self R.lookahead
  | some z => simp [GroupedRepair.projector,OwfCommit.GroupedRepair.select]

open HeavySourceEstimate (Projection)

/-- The two diagonal sectors give the full weight of the original
rotate, coarse read and reverse. The result concerns subnormalized
matrices and therefore also covers branches of zero probability. -/
theorem reverse_weight_split (S : Projection m) (D ρ : Operator m) :
    (D*ρ*Dᴴ).trace = (S.op*(D*ρ*Dᴴ)*S.op).trace +
      ((1-S.op)*(D*ρ*Dᴴ)*(1-S.op)).trace := by
  let σ := D*ρ*Dᴴ
  have square : (1-S.op)*(1-S.op) = 1-S.op := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, S.idem]
    simp
  change σ.trace = (S.op*σ*S.op).trace + ((1-S.op)*σ*(1-S.op)).trace
  rw [Matrix.trace_mul_cycle S.op σ S.op, Matrix.trace_mul_cycle (1-S.op) σ (1-S.op),
    S.idem, square, ← Matrix.trace_add, ← Matrix.add_mul]
  have total : S.op + (1-S.op) = 1 := by abel
  rw [total,Matrix.one_mul]

/-- On a blank-sector input the sector-compressed operator reproduces
exactly the part of the original reversed posterior in that sector. -/
theorem reverse_inside (S : Projection m) (D ρ : Operator m) (inside : S.op*ρ*S.op = ρ) :
    (S.op*D*S.op)*ρ*(S.op*D*S.op)ᴴ = S.op*(D*ρ*Dᴴ)*S.op := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, S.adjoint]
  calc
    _ = S.op * (D * (S.op*ρ*S.op) * Dᴴ) * S.op := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [inside]

end Reverse

end
end OwfCommit.RootLookaheadSector
