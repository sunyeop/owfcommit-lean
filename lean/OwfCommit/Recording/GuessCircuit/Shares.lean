import OwfCommit.Extraction.QueryReadout.Phase
import OwfCommit.Recording.GuessCircuit.Body
import OwfCommit.Binding.GuessEffect

/-! Read the selected share and preceding parity from the raw witness on every verified column. Invalid columns are projected away. -/
namespace OwfCommit.GuessCircuitShares

open ClassicalInteraction Matrix CompilerTarget
open HonestOpening TwoPhaseCommitment CopySetup NativeSenderOpening
open WordAlgorithmFields (guess)
open HonestImplementationShares (shareAt)
open QueryReadout (phase_product guess_eq)
open ContinuationTrial (phaseProduct)
open SenderMemoryReflect (diag)
open SenderMemoryDetect (sector)
open EdgeDephasing (selectionProjector)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 2200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.GuessEffect.shareIndex OwfCommit.GuessEffect.outputEffect
  OwfCommit.GuessEffect.beforeGate OwfCommit.GuessEffect.verifyGate
  OwfCommit.GuessEffect.measureGate from OwfCommit.Binding.GuessEffect

variable (A : Schedule) (R : PublicStop.Rule) (n : ℕ) (normal : A.normal n = true)
    (component : Fin (A.componentsPred n+1)) (T : OpeningTest)
local notation "P₀" => R.protocol A.copies.protocol
local notation "C₀" => A.copies
local notation "L₀" => A.copies.honestOpening.shareLabels T n
local notation "idx" => OwfCommit.GuessEffect.shareIndex A n normal component T

def check (j : Fin T.dim) := (P₀).verify n (T.transcript j) (T.bit j) (T.witness j)

def vector (j : Fin T.dim) :=
  shareAt A.copies n (guess (A.copies.count n) (T.witness j))

def sign (j : Fin T.dim) := parity ((List.ofFn (vector A n T j)).take component.val)

def pick (j : Fin T.dim) := vector A n T j component

include normal in
theorem decoded (j : Fin T.dim) (ok : check A R n T j = true) :
    (L₀).map (fun g => g j) = List.ofFn (vector A n T j) := by
  let reads (k : Fin (if (C₀).normal n then (C₀).componentsPred n+1 else 1)) (q : Fin T.dim) :=
    (((C₀).decode n (T.transcript q) (T.witness q)).map
      (fun data => data.shareVector k)).getD false
  change (List.ofFn reads).map (fun g => g j) = _
  have mode : (C₀).normal n = true := normal
  rw [List.map_ofFn]
  apply List.ext_getElem
  · simp only [List.length_ofFn,mode,ite_true]
  intro k left right
  have small : k < (C₀).componentsPred n + 1 := by simpa only [List.length_ofFn] using right
  let r₀ : Fin ((C₀).componentsPred n+1) := ⟨k,small⟩
  let z := ((C₀).pair n).symm (r₀,0)
  have raw := (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨word,copy,hw,seen,_,share,_⟩ := (C₀).verified_copy_share n
    normal (T.transcript j) (T.bit j) (T.witness j) raw z
  have bit : copy.bit = HonestImplementationPeek.single word :=
    (HonestImplementationSlots.sound A n z _ _ _ seen).1
  have index : ((C₀).pair n z).1.val = k := by simp [z,r₀]
  rw [index] at share
  have bound : k < (if (C₀).normal n then (C₀).componentsPred n+1 else 1) := by
    rw [mode]; exact small
  rw [List.getElem_ofFn,List.getElem_ofFn]
  change reads ⟨k,bound⟩ j = HonestImplementationPeek.single (guess ((C₀).count n) (T.witness j) z)
  rw [guess_eq hw]
  unfold reads
  cases hd : (C₀).decode n (T.transcript j) (T.witness j) with
  | none => simp [hd] at share
  | some data =>
    simp only [hd,Option.bind_some,List.getElem?_ofFn,dite_eq_left bound] at share
    exact (Option.some.inj share).trans bit

theorem picked (j : Fin T.dim) (ok : check A R n T j = true) :
    pick A n component T j = (L₀).get idx j := by
  have h := congrArg (fun w => w[component.val]?) (decoded A R n normal T j ok)
  have bound : component.val < (L₀).length := (idx).isLt
  have small : component.val < A.copies.componentsPred n + 1 := component.isLt
  simp only [List.getElem?_map,List.getElem?_eq_getElem bound,Option.map_some,
    List.getElem?_ofFn,dite_eq_left small] at h
  exact (Option.some.inj h).symm

local notation "phaseAt" => diag (sign A n component T)
local notation "verified" => selectionProjector (check A R n T)
local notation "native" => phaseProduct L₀ (idx).val
local notation "slot" => (L₀).get idx

theorem diagonal_eq {d : ℕ} (f : Fin d → Bool) : diag f = XorHybrid.bitPhaseMatrix f := by
  apply congrArg Matrix.diagonal
  funext i
  cases f i <;> simp [RowSynthesisMoments.phase]

theorem phase_eq : phaseAt * verified = native * verified := by
  rw [phase_product,diagonal_eq]
  simp only [selectionProjector,XorHybrid.bitPhaseMatrix,Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext j
  cases pass : check A R n T j with
  | false => simp
  | true =>
    simp only [decoded A R n normal T j pass]
    rfl

theorem sector_eq (b : Bool) :
    selectionProjector (fun j => pick A n component T j == b) * (phaseAt * verified) =
    selectionProjector (fun j => slot j == b) * (native * verified) := by
  rw [← phase_eq]
  simp only [selectionProjector,SenderMemoryReflect.diag,Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext j
  cases pass : check A R n T j with
  | false => simp
  | true => simp only [picked A R n normal component T j pass]

set_option maxHeartbeats 110000 in
theorem corrected (negate measure : Bool) :
    (if measure then ∑ b : Bool,
      let U := selectionProjector (fun j => pick A n component T j == b) * (phaseAt * verified)
      Uᴴ * OpeningHybrid.effect T negate * U
     else (phaseAt * verified)ᴴ * OpeningHybrid.effect T negate * (phaseAt * verified)) =
    OwfCommit.GuessEffect.outputEffect P₀ n T L₀ idx negate measure := by
  let act := fun U : Operator T.dim => Uᴴ * OpeningHybrid.effect T negate * U
  cases measure
  · exact congrArg act (phase_eq A R n normal component T)
  · have all : (∑ b : Bool, act (selectionProjector (fun j => pick A n component T j == b) *
          (phaseAt * verified))) =
        ∑ b : Bool, act (selectionProjector (fun j => slot j == b) * (native * verified)) :=
      Finset.sum_congr rfl fun b _ => congrArg act (sector_eq A R n normal component T b)
    exact all

end
end OwfCommit.GuessCircuitShares
