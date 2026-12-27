import OwfCommit.Extraction.PivotCircuit.Code
import OwfCommit.Recording.HeavySources.WorkspaceSender

/-! The lift to a retained sender preserves both indices of the canonical
continuation instrument, including every inconsistent zero column. -/
namespace OwfCommit.PivotCircuitBanksPath

open Matrix ClassicalInteraction NativeSenderOpening CHVWireOracle
open CHVPivotColumns CHVPivotColumnsNative HeavyWorkspaceSender
open CHVFullSpaceNode (Workspace binary liveControl)
open PivotCircuitCode (record)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2500
set_option maxHeartbeats 1300000

variable {s : ℕ} (C : Circuit) (L : Layout C.memory s) (O : Layout C.output s) (z : Fin s)
  (live : Transcript → Bool) (j : ℕ) (q : Coordinate C) (row : Message)

local notation "U" => circuit C L O z
local notation "T" => next C live j
local notation "V" => next U live j

structure Last (r : Option (Message × Coordinate C)) where
  path : (T r).Path ≃ (V r).Path
  index : ∀ b, Fin ((T r).instrument.rank b) ≃ Fin ((V r).instrument.rank (path b))
  out : ∀ b, (V r).report (path b) = (T r).report b
  same : ∀ b k, nextOperator U live j r (path b) (index b k) =
    L.extend L (nextOperator C live j r b k)

def last (r : Option (Message × Coordinate C)) : Last C L O z live j r := by
  rcases r with _ | ⟨_,mid⟩
  · exact ⟨Equiv.refl _,fun _ => Equiv.refl _,fun _ => rfl,fun _ _ => (L.extend_one).symm⟩
  · exact ⟨Equiv.refl _,fun _ => Equiv.refl _,fun _ => rfl,fun _ _ => rfl⟩

local notation "I₀" => (prompt C live j q row).instrument
local notation "I₁" => (prompt U live j q row).instrument
local notation "J₀" => (fun a => (ack C live j q row a).instrument)
local notation "J₁" => (fun a => (ack U live j q row a).instrument)

def stage (a : (prompt C live j q row).Path) :=
  last C L O z live j ((prompt C live j q row).report a)

local notation "E" => stage C L O z live j q row

def reports : (Pivot C live j q row).Path ≃ (Pivot U live j q row).Path :=
  Equiv.sigmaCongrRight (fun a : (prompt C live j q row).Path => (E a).path)

def actual : ActualFine I₀ J₀ ≃ ActualFine I₁ J₁ :=
  Equiv.sigmaCongrRight (fun a : (prompt C live j q row).Path =>
    Equiv.prodCongr (Equiv.refl _) (Equiv.sigmaCongr (E a).path (E a).index))

local notation "g" => reports C L O z live j q row

def fine (x : (Pivot C live j q row).Path) : Fine I₀ J₀ x ≃ Fine I₁ J₁ (g x) :=
  Equiv.prodCongr (Equiv.refl _) ((E x.1).index x.2)

def ranks (x : (Pivot C live j q row).Path) :
    Fin ((Pivot C live j q row).instrument.rank x) ≃
      Fin ((Pivot U live j q row).instrument.rank (g x)) :=
  ((actualIndex I₀ J₀ x).trans (actual C L O z live j q row)).trans
    (actualIndex I₁ J₁ (g x)).symm

theorem ranks_encode (x : (Pivot C live j q row).Path) (p : Fine I₀ J₀ x) :
    ranks C L O z live j q row x (encodeFine I₀ J₀ x p) =
      encodeFine I₁ J₁ (g x) (fine C L O z live j q row x p) := by
  exact congrArg (fun v => (actualIndex I₁ J₁ (g x)).symm
      (actual C L O z live j q row v))
    ((actualIndex I₀ J₀ x).apply_symm_apply ⟨x.1,p.1,x.2,p.2⟩)

def chrono : Chronological C live j q row ≃ Chronological U live j q row :=
  Equiv.sigmaCongr g (fine C L O z live j q row)

theorem chrono_op (x : Chronological C live j q row) :
    chronologicalOperator U live j q row (chrono C L O z live j q row x) =
      L.extend L (chronologicalOperator C live j q row x) := by
  let a := x.1.1
  let b := x.1.2
  have h := (E a).same b x.2.2
  have t := congrArg (fun A : Operator L.dim =>
    A * L.extend L ((C.send j q.1 q.2).instrument.kraus a x.2.1)) h
  exact t.trans (L.extend_mul L L
    (nextOperator C live j ((prompt C live j q row).report a) b x.2.2)
    ((C.send j q.1 q.2).instrument.kraus a x.2.1)).symm

open private OwfCommit.CHVWireOracle.bitReport from OwfCommit.Extraction.CHV.WireOracle

theorem pivot_report (x : (Pivot C live j q row).Path) :
    (Pivot U live j q row).report (g x) = (Pivot C live j q row).report x :=
  (E x.1).out x.2

variable (offset pos w : ℕ)
local notation "time" => (offset+2*pos)
local notation "row₀" => InteractiveHashing.encodeRow (n := w) pos
local notation "P" => CHVCoherentRow.rowProgram C live offset pos w q
local notation "P₁" => CHVCoherentRow.rowProgram U live offset pos w q

theorem bit_report (h : Bits w) (x : (P h).Path) :
    (P₁ h).report (reports C L O z live time q (row₀ h) x) = (P h).report x := by
  have same (v : Option (Message × Coordinate C)) :
      OwfCommit.CHVWireOracle.bitReport U v = OwfCommit.CHVWireOracle.bitReport C v := by
    rcases v with _ | ⟨_ | ⟨_,_ | ⟨_,_⟩⟩,_⟩ <;> rfl
  exact (congrArg (OwfCommit.CHVWireOracle.bitReport U)
    (pivot_report C L O z live time q (row₀ h) x)).trans (same _)

def workspace : Workspace P ≃ Workspace P₁ :=
  Equiv.optionCongr (Equiv.sigmaCongrRight (fun h : Bits w =>
    Equiv.sigmaCongr (reports C L O z live time q (row₀ h))
      (ranks C L O z live time q (row₀ h))))

local notation "W" => workspace C L O z live q offset pos w

theorem binary_eq (x : Workspace P) : binary P₁ (W x) = binary P x := by
  rcases x with _ | ⟨h,p,k⟩
  · rfl
  · exact congrArg (fun v : Option (Bool × Coordinate C) => (v.map Prod.fst).getD false)
      (bit_report C L O z live q offset pos w h p)

theorem ctl_eq (h : Bits w) (x : Workspace P) : liveControl P₁ h (W x) = liveControl P h x := by
  rcases x with _ | ⟨h',p,k⟩
  · rfl
  · let y := reports C L O z live time q (row₀ h') p
    let i := ranks C L O z live time q (row₀ h') p k
    by_cases he : h' = h
    · subst h
      exact (CHVFullSpaceNode.liveControl_current P₁ h' y i).trans
        ((congrArg (Option.map Prod.snd) (bit_report C L O z live q offset pos w h' p)).trans
          (CHVFullSpaceNode.liveControl_current P h' p k).symm)
    · exact (CHVFullSpaceNode.liveControl_foreign P₁ h h' he y i).trans
        (CHVFullSpaceNode.liveControl_foreign P h h' he p k).symm

theorem record_eq (h : Bits w) (x : Chronological C live time q (row₀ h)) :
    W (record C live offset pos w q h x) =
      record U live offset pos w q h (chrono C L O z live time q (row₀ h) x) := by
  let y := reports C L O z live time q (row₀ h) x.1
  exact congrArg (fun k => (some ⟨h,y,k⟩ : Workspace P₁))
    (ranks_encode C L O z live time q (row₀ h) x.1 x.2)

end
end OwfCommit.PivotCircuitBanksPath
