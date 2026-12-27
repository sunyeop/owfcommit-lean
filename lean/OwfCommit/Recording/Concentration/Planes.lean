import OwfCommit.Recording.Concentration.Spectrum
import OwfCommit.Recording.Concentration.Coin

/-! The two alternating projections on the initialized register.
No choice of basis for the complementary subspace is required. The maps
J and PJ - J(J*PJ) represent both sectors without divisions. -/
namespace OwfCommit.EstimateConcentrationPlanes

open Matrix ClassicalInteraction InteractiveHashing CHVSetupBound
open ProverInstruments HeavySourceEstimate PhysicalReadout ExtractionBoundMass
open EstimateConcentrationSpectrum EstimateConcentrationCoin
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {d e : ℕ}

structure Frame (d e : ℕ) where
  P : Projection e
  Q : Projection e
  J : Matrix (Fin e) (Fin d) ℂ
  iso : Jᴴ * J = 1
  range_eq : Q.op = J * Jᴴ

def physicalFrame (G : Dilation d) : Frame d (d * (3 * G.workspace)) where
  P := ⟨Layout.P G, Layout.P_adjoint G, Layout.P_squared G⟩
  Q := ⟨Layout.Q G, Layout.Q_adjoint G, Layout.Q_squared G⟩
  J := Layout.J G
  iso := Layout.J_iso G
  range_eq := Layout.Q_eq G

variable (F : Frame d e)

def effect := F.Jᴴ * F.P.op * F.J

def residual := F.P.op * F.J - F.J * effect F

def embed (b : Bool) := if b then F.J else residual F

def enter (c : Bool) := if c then effect F else 1
def leave (b : Bool) := if b then 1 else 1 - effect F

theorem q_init : F.Q.op * F.J = F.J := by
  rw [F.range_eq,Matrix.mul_assoc,F.iso,Matrix.mul_one]

theorem init_residual : F.Jᴴ * residual F = 0 := by
  rw [residual,Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,F.iso,Matrix.one_mul,
    effect, sub_self]

theorem q_residual : F.Q.op * residual F = 0 := by
  rw [F.range_eq, Matrix.mul_assoc,init_residual, Matrix.mul_zero]

theorem p_residual : F.P.op * residual F = F.P.op * F.J * (1 - effect F) := by
  rw [residual,Matrix.mul_sub,← Matrix.mul_assoc,F.P.idem,← Matrix.mul_assoc,
    Matrix.mul_sub,Matrix.mul_one]

theorem gram_residual : (residual F)ᴴ * residual F = effect F * (1-effect F) := by
  have adj : (residual F)ᴴ = F.Jᴴ * F.P.op - (effect F)ᴴ * F.Jᴴ := by
    rw [residual,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul,F.P.adjoint]
  rw [adj,Matrix.sub_mul,Matrix.mul_assoc _ F.Jᴴ,init_residual, Matrix.mul_zero,sub_zero,
    Matrix.mul_assoc,p_residual,← Matrix.mul_assoc,← Matrix.mul_assoc]
  rfl

theorem q_same (b c : Bool) :
    F.Q.outcome c * embed F b = embed F c * (if b = c then (1 : Operator d) else 0) := by
  cases b <;> cases c <;>
    simp [Projection.outcome, embed, Matrix.sub_mul, q_init, q_residual]

theorem p_leave (b : Bool) : F.P.op * embed F b = F.P.op * F.J * leave F b := by
  cases b
  · exact p_residual F
  · simp [embed,leave]

theorem q_enter (c : Bool) : F.Q.outcome c * (F.P.op * F.J) = embed F c * enter F c := by
  have eq : F.Q.op * (F.P.op * F.J) = F.J * effect F := by
    rw [F.range_eq,effect,Matrix.mul_assoc,Matrix.mul_assoc]
  cases c <;> simp [Projection.outcome, embed, enter, Matrix.sub_mul, eq,residual]

def transfer (b y c : Bool) : Operator d :=
  if y then enter F c * leave F b
  else (if b = c then 1 else 0) - enter F c * leave F b

/-- A pair first measures P with outcome y and then Q with outcome c. -/
theorem pair (b y c : Bool) :
    F.Q.outcome c * (F.P.outcome y * embed F b) = embed F c * transfer F b y c := by
  have pos : F.Q.outcome c * (F.P.op * embed F b) = embed F c * (enter F c * leave F b) := by
    rw [p_leave,← Matrix.mul_assoc,q_enter,Matrix.mul_assoc]
  cases y with
  | true => exact pos
  | false =>
    change F.Q.outcome c * ((1 - F.P.op) * embed F b) =
      embed F c * ((if b = c then 1 else 0) - enter F c * leave F b)
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,q_same,pos,Matrix.mul_sub]

def load (b : Bool) (σ : Operator d) := embed F b * σ * (embed F b)ᴴ

theorem load_pos (b : Bool) {σ : Operator d} (pos : σ.PosSemidef) :
    (load F b σ).PosSemidef := pos.mul_mul_conjTranspose_same _

theorem pair_load (b y c : Bool) (σ : Operator d) :
    F.Q.branch c (F.P.branch y (load F b σ)) =
      load F c (push (transfer F b y c) σ) := by
  have adj := congrArg Matrix.conjTranspose (pair F b y c)
  simp only [Matrix.conjTranspose_mul, Projection.outcome_adjoint] at adj
  calc
    _ = (F.Q.outcome c * (F.P.outcome y * embed F b)) * σ *
        (((embed F b)ᴴ * F.P.outcome y) * F.Q.outcome c) := by
      simp only [Projection.branch,load,Matrix.mul_assoc]
    _ = _ := by rw [pair, adj]; simp only [load,push,Matrix.mul_assoc]

end
end OwfCommit.EstimateConcentrationPlanes
