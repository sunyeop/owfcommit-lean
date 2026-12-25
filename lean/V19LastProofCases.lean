import V19LastProofArm
import V19LastProofControlled
import V19LastProofSuffix

/-! Both physical opening arms use the literal full and cycle words from
the measured row. The first marker bit retains the mass of accepted
columns without renormalization. -/
namespace OwfCommit.V19LastProofCases

open ArgumentReduction ClassicalInteraction GraphInteraction HamiltonianProtocol Matrix ProverInstruments
open EdgeDephasing ProverResponseLaw ResponseMeasurement SimulatorCost V19NPLocalResponse V19SharedOpeningProgram
open V19OpeningCommonLayoutCore
open V19OpeningCommonLayout (inputCoord)
open V19LastProofArm (Arm Coord desc branch marked marked_score)
open V19LastProofView (View)
open V19CHVBranchTransport (embed)
open V19FiniteGateSet (basis)
open V19OpeningNativeControl (encoding)
open V19OpeningTerminalRail (prepareWord readWord)
open V19BridgeProofPad (matrix position)
open V19NPStreamSource (Frame)
open scoped Classical

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 2500

open private OwfCommit.V19NPLocalResponse.verifyLabel from V19NPLocalResponse
open private OwfCommit.V19NPLocalOpening.programScore from V19NPLocalOpening

noncomputable section

local notation "wide" => V19OpeningCommonLayout.width

theorem blank (p e : ℕ) (i : Coord p) :
    desc (inputCoord p e i) = desc i ++ List.replicate (wide p e - p) false := by
  have zero : basis 2 (V19OpeningCommonLayout.flags (false,false)) = 0 := by
    apply (basis 2).symm.injective
    rw [Equiv.symm_apply_apply,V19CoherentProofPad.unzero]
    funext j
    simp [V19OpeningCommonLayout.flags,V19CoherentProofPad.zeros]
  have eq : inputCoord p e i = position (p+1+e) 2 (position (p+1) e (position p 1 i)) := by
    change V19CHVStartupWirePadding.pairBasis (p+1+e) 2
      (position (p+1) e (position p 1 i),basis 2 (V19OpeningCommonLayout.flags (false,false))) = _
    rw [zero]
    rfl
  rw [eq,V19LastProofArm.desc_position,V19LastProofArm.desc_position,V19LastProofArm.desc_position]
  simp only [List.append_assoc,← List.replicate_add]
  rw [show wide p e - p = 1+e+2 from by unfold V19OpeningCommonLayout.width; omega]

theorem clean (q : ℕ) : position q 2 = encoding (q := q) false := by
  apply Function.Embedding.ext
  intro i
  obtain ⟨x,rfl⟩ := (basis q).surjective i
  change V19CHVStartupWirePadding.pairBasis q 2 (basis q x,0) = _
  rw [V19CHVStartupWirePadding.pairBasis_apply,Equiv.symm_apply_apply,V19CoherentProofPad.unzero,
    V19OpeningNativeControl.encoding_at]
  apply congrArg (basis (q+2))
  funext i
  refine Fin.addCases (fun j => ?_) (fun j : Fin 2 => ?_) i
  · simp [V19OpeningNativeControl.bits]
  · simp [V19OpeningNativeControl.bits,V19CoherentProofPad.zeros]

variable {R : Relation} (A : Program R) (P : BitProtocol) (n p : ℕ)
  (x : Message) (G : GraphInstance) (j : ℕ) (t : Commitments G.vertices) (c : Message)
  {m : ℕ} (s : Fin m) (e : Edge G.vertices)

local notation "W" => adaptiveAnswers A n p x G j t c
local notation "fit" => adaptiveFit A n p x G j t c
local notation "env" => adaptiveEnv A n p x G j t c
local notation "q" => wide p env
local notation "ini" => inputCoord p env
local notation "fullWord" => V19OpeningCommonLayout.word W fit false
local notation "rot" => rotationWord A n p x G j t c
local notation "L" => V19OpeningTerminalDecode.layout A n p x G j t c m false
local notation "C" => V19OpeningTerminalDecode.layout A n p x G j t c m true
local notation "Y" => V19OpeningTerminalRecorded.program A P n p x G j t c e

def coherent : Arm p :=
  marked (r := 0) ini (blank p env) fullWord
    (fun a => (L).flag P n false a && (L).full.labels.present s a)
    (fun a (i : Fin s.val) => (L).full.labels.measuredBit ⟨i.val,i.isLt.trans s.isLt⟩ a)
    [] rot
    (fun a => (L).full.labels.measuredBit s a :: (L).full.labels.witness s a)
    (fun _ => True) ((C).flag P n true)

def recorded : Arm p :=
  marked (r := 2) ini (blank p env) fullWord
    ((L).flag P n false) (fun a i => (L).full.labels.measuredBit i a)
    (prepareWord rot) (readWord rot)
    (fun a => (Y).bit (V19LastProofRail.forget a) :: (Y).witness (V19LastProofRail.forget a))
    (fun pat => pat s = false) V19LastProofRail.accept

attribute [local irreducible] V19OpeningCommonLayout.word V19SharedOpeningProgram.adaptivePhysical

theorem coherent_score (hit : (edgeOrder G.vertices)[s.val]? = some e)
    (b : Bool) (σ : Operator (2^p)) :
    (coherent A P n p x G j t c s).score P n (t e) b σ =
      ∑ past : Bits s.val, V19OpeningTerminalCoherent.score A P n p x G j t c s past b σ := by
  rw [coherent,marked_score]
  simp only [Finset.filter_true_of_mem (fun _ _ => trivial)]
  apply Finset.sum_congr rfl
  intro past _
  have tr : ∀ i, (L).full.labels.transcript s i = t e := by
    intro i
    change (((edgeOrder G.vertices)[s.val]?).map t).getD [] = _
    rw [hit]
    rfl
  rw [branch,V19LastProofArm.empty,Matrix.one_mul]
  have verify : OwfCommit.V19NPLocalResponse.verifyLabel (L).full.labels P n s =
      fun i => P.verify n (t e) ((L).full.labels.measuredBit s i) ((L).full.labels.witness s i) := by
    funext i
    simp only [OwfCommit.V19NPLocalResponse.verifyLabel,tr]
  rw [V19OpeningTerminalCoherent.score,verify]
  simp only [run,Matrix.one_mul]
  rfl

theorem recorded_score (b : Bool) (σ : Operator (2^p)) :
    (recorded A P n p x G j t c s e).score P n (t e) b σ =
      ∑ pat ∈ Finset.univ.filter (fun v : Bits m => v s = false),
        V19OpeningTerminalRecorded.score A P n p x G j t c e pat b σ := by
  rw [recorded,marked_score]
  apply Finset.sum_congr rfl
  intro pat _
  rw [branch,matrix,clean]
  exact V19LastProofControlled.run_score rot (Y).bit (Y).witness P n (t e) b
    (selectionProjector (V19OpeningTerminalRecorded.keep P n L pat) * (run fullWord * insert ini)) σ

def selected (coin : Bits 2) : Arm p :=
  if coin = fun _ => false then coherent A P n p x G j t c s
  else recorded A P n p x G j t c s e

theorem quarters (u v : ℝ) :
    ∑ coin : Bits 2, (1/4 : ℝ) * (if coin = fun _ => false then u else v) =
      (1/4 : ℝ) * u + (3/4 : ℝ) * v := by
  have card : Fintype.card (Bits 2) = 4 := by
    change Fintype.card (Fin 2 → Bool) = 4
    simp
  have eq (coin : Bits 2) :
      (if coin = fun _ => false then u else v) =
      v + if coin = fun _ => false then u-v else 0 := by split <;> ring
  simp_rw [eq,mul_add]
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  simp [card]
  ring

theorem score (hit : (edgeOrder G.vertices)[s.val]? = some e)
    (b : Bool) (σ : Operator (2^p)) :
    (∑ coin : Bits 2, (1/4 : ℝ) * (selected A P n p x G j t c s e coin).score P n (t e) b σ) =
      V19OpeningTerminalScore.score A P n p x G j t c s b σ := by
  have eq (coin : Bits 2) : (selected A P n p x G j t c s e coin).score P n (t e) b σ =
      if coin = fun _ => false then (coherent A P n p x G j t c s).score P n (t e) b σ
      else (recorded A P n p x G j t c s e).score P n (t e) b σ := by
    unfold selected
    split <;> rfl
  simp_rw [eq]
  rw [quarters,coherent_score A P n p x G j t c s e hit,recorded_score,V19OpeningTerminalScore.score,
    hit,Option.elim_some]

end
end OwfCommit.V19LastProofCases
