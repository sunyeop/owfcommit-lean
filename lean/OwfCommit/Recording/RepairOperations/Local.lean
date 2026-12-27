import OwfCommit.Recording.Estimates.UniformEstimateActive
import OwfCommit.Recording.ResponseSampler.Local

/-! The local observable produced by a read, inverse and conditional repair
on a fresh workspace. The spectator slots are absent at this interface. -/
namespace OwfCommit.RepairOperation

open Matrix ClassicalInteraction HeavyWorkspaceSender MeasuredProgramPlan
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} [Fintype X] [Fintype Y] {d D k : ℕ}

def ipull (I : Instrument Y d) (E : Y → Operator d) : Operator d :=
  ∑ y, ∑ j, (I.kraus y j)ᴴ * E y * I.kraus y j

def Exact (e : Fin d ↪ Fin D) (P : Plan Y D k) (t : ℕ) (I : Instrument Y d) : Prop :=
  ∀ E : Y → Operator D, (eval P t [] E).submatrix e e =
    ipull I (fun y => (E y).submatrix e e)

variable (J : Instrument X d)
abbrev localDim := d * InstrumentDilation.workspace J
abbrev localLayout := Layout.product d (InstrumentDilation.workspace J)
def blank (i : Fin d) : Fin (localDim J) := finProdFinEquiv (i,InstrumentDilation.blank J)

def compress (M : Operator (localDim J)) : Operator d := M.submatrix (blank J) (blank J)

variable [DecidableEq Y] (read : Fin (localDim J) → Y) (repair : Y → Instrument Bool (localDim J))

def localPull (E : Bool → Operator d) : Operator d :=
  compress J (∑ z, ∑ b, ∑ j,
    let K : Operator (localDim J) := (repair z).kraus b j * GroupedRepair.projector (TrialDilation.forward J) read z
    Kᴴ * (show Operator (localDim J) from (localLayout J).extend (localLayout J) (E b)) * K)

def LocalExact (e : Fin d ↪ Fin D) (P : Plan Bool D k) (t : ℕ) : Prop :=
  ∀ E : Bool → Operator D, (eval P t [] E).submatrix e e =
    localPull J read repair (fun b => (E b).submatrix e e)

end
end OwfCommit.RepairOperation
