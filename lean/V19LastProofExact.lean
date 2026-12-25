import V19LastProofColumns
import V19LastProofDecode

/-! The measured suffix and final local arms form one two-stage physical
test. The equality holds on arbitrary input operators, before any use
of support or reachability. -/
namespace OwfCommit.V19LastProofExact

open ClassicalInteraction Matrix SimulatorCost V19FiniteGateSet
open V19DecodeProofWalk (Steps)
open V19BootProofScript (History)
open V19LastProofLocal (Test)
open V19LastProofArm (Coord desc desc_inj desc_length)
open V19LastProofPack (blank blank_position)
open V19LastProofView (View)
open V19ScheduleProofPlan (Plan pad pad_read bytes)
open V19CoherentProofShape (Setup physical)
open V19CoherentProofLayout (stage)
open V19CoherentProofStage (ComputesPlan Bounded state)
open V19BridgeProofPad (matrix position widen Correct)
open V19BridgeProofPrepare (direct)
open V19UniformWordMachine (Machine)
open V19MeasuredGateError (kraus)
open ProverResponseLaw (insert)
open V19PathProofTree (traces length_outcome outcome_injective)
open V19CHVBranchTransport (embed)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2400

open V19LastProofPlan
open V19LastProofRotate (placed tick tick_eq)
open V19LastProofSteps (prior second third)
open V19CoherentProofPad (slice)
open private OwfCommit.V19NPLocalResponse.insert_comp from V19NPLocalResponse

variable {p e t k a : ℕ} (A : Job p e t) (C : Covers A a k)
    (header : List Bool) (M : Machine)
    (ok : ComputesPlan (setup p a k t header) M (plan A C))

local notation "B" => setup p a k t header
local notation "β" => fun _ : Fin k => false
local notation "T" => traces A.calls
local notation "G" => second (p := p) (a := a) (k := k) (t := t) header M
local notation "H" => third (p := p) (a := a) (k := k) (t := t) header M
local notation "I" => prior (p := p) (a := a) (k := k) (t := t) header M

open V19LastProofDecode (coin results privateBits decode)
open V19LastProofColumns (Path history history_len result unit start close forward amplitude)
open V19LastProofBlocks (Probe)
open private OwfCommit.V19FiniteGateSet.scale_square from V19FiniteGateSet

local notation "init" => forward (p := p) (a := a) (k := k) (t := t) header M
local notation "J" => start (a := a) (k := k) A header M
local notation "K" => close (a := a) (k := k) A header M
local notation "tape" => results p a e k t header
local notation "bit" => coin p a t header

def unitAt (v : List Bool) := arm A C (bit v) (tape v)

def test : Test p where
  q := physical B M
  fits := V19LastProofColumns.room header M
  prepare := init
  read := tick B M ⟨t+1,by change _ < t+2; omega⟩
  label j := (unitAt A C header (desc j)).label (privateBits p a (desc j))
  accept j := (unitAt A C header (desc j)).accept (privateBits p a (desc j))

include C in
theorem brief (h : History e) (l : h.length = t) :
    short e t (expand k h) = ⟨h,l.le⟩ := by
  simpa only [List.append_nil] using recover A C h l []

include ok in
theorem embeds (z : Path A) :
    View.Embeds (test A C header M).view (unit A C z).view (J z) (K z) := by
  have len := history_len A z
  have atFront := decode (p := p) (a := a) (k := k) header M z.1 _ len [β] (by simp)
  have atBack := decode (p := p) (a := a) (k := k) header M z.1 _ len [β,β] (by simp)
  refine ⟨?_,?_,?_⟩
  · have f := V19LastProofSteps.finish A C header M ok z.1 _ len
    rw [← brief A C _ len] at f
    exact f
  · intro i
    change (arm A C (bit (desc (J z i))) (tape (desc (J z i)))).label
      (privateBits p a (desc (J z i))) = _
    obtain ⟨a₁,a₂,a₃⟩ := atFront i
    simp only [start,second] at *
    rw [a₂,a₃,a₁]
    rfl
  · intro i
    change (arm A C (bit (desc (K z i))) (tape (desc (K z i)))).accept
      (privateBits p a (desc (K z i))) = _
    have E : privateBits p a (desc (K z i)) = i ∧ bit (desc (K z i)) = z.1 ∧
        tape (desc (K z i)) = short e t (expand k (history A z)) := by
      simpa only [close,third,List.append_assoc,List.cons_append,List.nil_append] using atBack i
    obtain ⟨a₁,a₂,a₃⟩ := E
    rw [a₂,a₃,a₁]
    rfl

include C in
theorem unique (z w : Path A) (ne : z ≠ w) (i j : Coord (p+a)) : K z i ≠ K w j := by
  intro eq
  have get (v : Path A) (b : Coord (p+a)) :
      bit (desc (K v b)) = v.1 ∧
      (tape (desc (K v b))).val = history A v := by
    obtain ⟨_,c,h⟩ := decode (p := p) (a := a) (k := k) header M v.1 _
      (history_len A v) [β,β] (by simp) b
    rw [brief A C _ (history_len A v)] at h
    simpa only [close,third,List.append_assoc,List.cons_append,List.nil_append] using
      And.intro c (congrArg Subtype.val h)
  have u := get z i
  rw [eq] at u
  refine ne (Prod.ext (u.1.symm.trans (get w j).1) ?_)
  exact outcome_injective A.calls (fun h _ W E => (C.valid h W E).2.1) t []
    (show ([] : History e).length + t = t by simp) (u.2.symm.trans (get w j).2)

theorem quarter {d q : ℕ} (F : Matrix (Fin d) (Fin q) ℂ) (D σ : Operator q) :
    embed ((invSqrtTwo^2 : ℂ) • (F * D)) σ =
      (1/4 : ℝ) • embed F (embed D σ) := by
  have real : star invSqrtTwo = invSqrtTwo := by simp [invSqrtTwo]
  rw [embed,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,star_pow,real,pow_two,OwfCommit.V19FiniteGateSet.scale_square]
  simp only [embed,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  ext i j : 1
  norm_num [Matrix.smul_apply,Complex.real_smul]

theorem path_score (z : Path A) (P : BitProtocol) (n : ℕ) (v : Transcript) (b : Bool)
    (σ : Operator (2^p)) :
    (unit A C z).view.score P n v b (embed (amplitude A C z) σ) =
      (1/4 : ℝ) * (A.test z.1 ⟨history A z,(history_len A z).le⟩).score P n v b
        (embed (result A z) σ) := by
  rw [amplitude,quarter]
  refine (Probe.scale _ _ _ _).trans ?_
  apply congrArg ((1/4 : ℝ) * ·)
  change (unit A C z).score P n v b (embed (result A z) σ) = _
  rw [unit,V19LastProofColumns.selected,brief A C _ (history_len A z)]
  exact V19LastProofPad.score _ _ _ _ _ _ _

include ok in
theorem score (P : BitProtocol) (n : ℕ) (v : Transcript) (b : Bool) (σ : Operator (2^p)) :
    (test A C header M).score P n v b σ =
      ∑ y : (T t []).Path, ∑ x : Bits 2,
        (1/4 : ℝ) * (A.test x ⟨(T t []).outcome y, (history_len A (x,y)).le⟩).score P n v b
          (embed ((T t []).product y) σ) := by
  have step := View.sum (n := fun _ : Path A => 2^(p+a)) (test A C header M).view
    (fun z => (unit A C z).view) J K (embeds A C header M ok)
    (unique A C header M) (amplitude A C) σ P n v b
  have col : (test A C header M).columns = ∑ z : Path A, insert (J z) * amplitude A C z :=
    V19LastProofColumns.columns A C header M ok
  rw [Test.score,col]
  refine step.trans ?_
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  exact path_score A C (x,y) P n v b σ

end
end OwfCommit.V19LastProofExact
