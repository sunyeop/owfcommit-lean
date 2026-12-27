import OwfCommit.Opening.TerminalCircuit.Arm
import OwfCommit.Opening.TerminalCircuit.Controlled
import OwfCommit.Opening.TerminalCircuit.Suffix

/-! Both physical opening arms use the literal full and cycle words from
the measured row. The first marker bit retains the mass of accepted
columns without renormalization. -/
namespace OwfCommit.TerminalCircuitCases

open ArgumentReduction ClassicalInteraction GraphInteraction HamiltonianProtocol Matrix ProverInstruments
open EdgeDephasing ProverResponseLaw ResponseMeasurement SimulatorCost NPLocalResponse SharedOpeningProgram
open OpeningCommonLayoutCore
open OpeningCommonLayout (inputCoord)
open TerminalCircuitArm (Arm Coord desc branch marked marked_score)
open TerminalCircuitView (View)
open CHVBranchTransport (embed)
open FiniteGateSet (basis)
open OpeningNativeControl (encoding)
open OpeningTerminalRail (prepareWord readWord)
open ArgumentImplementationPad (matrix position)
open NPStreamSource (Frame)
open scoped Classical

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 2500

open private OwfCommit.NPLocalResponse.verifyLabel from OwfCommit.Arguments.Provers.LocalResponse
open private OwfCommit.NPLocalOpening.programScore from OwfCommit.Arguments.Provers.LocalOpening

noncomputable section

local notation "wide" => OpeningCommonLayout.width

theorem blank (p e : ℕ) (i : Coord p) :
    desc (inputCoord p e i) = desc i ++ List.replicate (wide p e - p) false := by
  have zero : basis 2 (OpeningCommonLayout.flags (false,false)) = 0 := by
    apply (basis 2).symm.injective
    rw [Equiv.symm_apply_apply,CoherentSimulationPad.unzero]
    funext j
    simp [OpeningCommonLayout.flags,CoherentSimulationPad.zeros]
  have eq : inputCoord p e i = position (p+1+e) 2 (position (p+1) e (position p 1 i)) := by
    change CHVStartupWirePadding.pairBasis (p+1+e) 2
      (position (p+1) e (position p 1 i),basis 2 (OpeningCommonLayout.flags (false,false))) = _
    rw [zero]
    rfl
  rw [eq,TerminalCircuitArm.desc_position,TerminalCircuitArm.desc_position,TerminalCircuitArm.desc_position]
  simp only [List.append_assoc,← List.replicate_add]
  rw [show wide p e - p = 1+e+2 from by unfold OpeningCommonLayout.width; omega]

theorem clean (q : ℕ) : position q 2 = encoding (q := q) false := by
  apply Function.Embedding.ext
  intro i
  obtain ⟨x,rfl⟩ := (basis q).surjective i
  change CHVStartupWirePadding.pairBasis q 2 (basis q x,0) = _
  rw [CHVStartupWirePadding.pairBasis_apply,Equiv.symm_apply_apply,CoherentSimulationPad.unzero,
    OpeningNativeControl.encoding_at]
  apply congrArg (basis (q+2))
  funext i
  refine Fin.addCases (fun j => ?_) (fun j : Fin 2 => ?_) i
  · simp [OpeningNativeControl.bits]
  · simp [OpeningNativeControl.bits,CoherentSimulationPad.zeros]

variable {R : Relation} (A : Program R) (P : BitProtocol) (n p : ℕ)
  (x : Message) (G : GraphInstance) (j : ℕ) (t : Commitments G.vertices) (c : Message)
  {m : ℕ} (s : Fin m) (e : Edge G.vertices)

local notation "W" => adaptiveAnswers A n p x G j t c
local notation "fit" => adaptiveFit A n p x G j t c
local notation "env" => adaptiveEnv A n p x G j t c
local notation "q" => wide p env
local notation "ini" => inputCoord p env
local notation "fullWord" => OpeningCommonLayout.word W fit false
local notation "rot" => rotationWord A n p x G j t c
local notation "L" => OpeningTerminalDecode.layout A n p x G j t c m false
local notation "C" => OpeningTerminalDecode.layout A n p x G j t c m true
local notation "Y" => OpeningTerminalRecorded.program A P n p x G j t c e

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
    (fun a => (Y).bit (TerminalCircuitRail.forget a) :: (Y).witness (TerminalCircuitRail.forget a))
    (fun pat => pat s = false) TerminalCircuitRail.accept

attribute [local irreducible] OpeningCommonLayout.word SharedOpeningProgram.adaptivePhysical

theorem coherent_score (hit : (edgeOrder G.vertices)[s.val]? = some e)
    (b : Bool) (σ : Operator (2^p)) :
    (coherent A P n p x G j t c s).score P n (t e) b σ =
      ∑ past : Bits s.val, OpeningTerminalCoherent.score A P n p x G j t c s past b σ := by
  rw [coherent,marked_score]
  simp only [Finset.filter_true_of_mem (fun _ _ => trivial)]
  apply Finset.sum_congr rfl
  intro past _
  have tr : ∀ i, (L).full.labels.transcript s i = t e := by
    intro i
    change (((edgeOrder G.vertices)[s.val]?).map t).getD [] = _
    rw [hit]
    rfl
  rw [branch,TerminalCircuitArm.empty,Matrix.one_mul]
  have verify : OwfCommit.NPLocalResponse.verifyLabel (L).full.labels P n s =
      fun i => P.verify n (t e) ((L).full.labels.measuredBit s i) ((L).full.labels.witness s i) := by
    funext i
    simp only [OwfCommit.NPLocalResponse.verifyLabel,tr]
  rw [OpeningTerminalCoherent.score,verify]
  simp only [run,Matrix.one_mul]
  rfl

theorem recorded_score (b : Bool) (σ : Operator (2^p)) :
    (recorded A P n p x G j t c s e).score P n (t e) b σ =
      ∑ pat ∈ Finset.univ.filter (fun v : Bits m => v s = false),
        OpeningTerminalRecorded.score A P n p x G j t c e pat b σ := by
  rw [recorded,marked_score]
  apply Finset.sum_congr rfl
  intro pat _
  rw [branch,matrix,clean]
  exact TerminalCircuitControlled.run_score rot (Y).bit (Y).witness P n (t e) b
    (selectionProjector (OpeningTerminalRecorded.keep P n L pat) * (run fullWord * insert ini)) σ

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
      OpeningTerminalScore.score A P n p x G j t c s b σ := by
  have eq (coin : Bits 2) : (selected A P n p x G j t c s e coin).score P n (t e) b σ =
      if coin = fun _ => false then (coherent A P n p x G j t c s).score P n (t e) b σ
      else (recorded A P n p x G j t c s e).score P n (t e) b σ := by
    unfold selected
    split <;> rfl
  simp_rw [eq]
  rw [quarters,coherent_score A P n p x G j t c s e hit,recorded_score,OpeningTerminalScore.score,
    hit,Option.elim_some]

end
end OwfCommit.TerminalCircuitCases
