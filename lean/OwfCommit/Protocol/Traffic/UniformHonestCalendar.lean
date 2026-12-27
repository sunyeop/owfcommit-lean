import OwfCommit.Protocol.Traffic.UniformHonestIH
import OwfCommit.Trees.ExchangeGrammar

/-!
Bound the work in each phase using the two schedules generated from the honest random
tape. The bound applies to every threshold choice.
-/
namespace OwfCommit.UniformHonestCalendar

open NativeHonestTree NativeTape NativeTape.Reader NativeTreeProtocol ThresholdParameters ExchangeCost
open scoped Classical
noncomputable section

open private OwfCommit.HonestTapeCost.Poly OwfCommit.HonestTapeCost.Poly.mono
  OwfCommit.HonestTapeCost.Poly.add OwfCommit.HonestTapeCost.Poly.mul
  OwfCommit.HonestTapeCost.Poly.pow OwfCommit.HonestTapeCost.Poly.constant from OwfCommit.Trees.HonestTapeCost

private abbrev Poly := OwfCommit.HonestTapeCost.Poly

/-- Gate budget per native phase invocation, including completing and
serializing the committed node labels. -/
def phaseBudget (n N d : ℕ) : ℕ :=
  109 * (nodeWidthBound n N d+1)^2 * treeJobBound n N

section ExactSchedule

variable {n : ℕ} (code : Bits n → Message) (s : Shape) (pred : ℕ)
  (H : HonestOpening.Primitives) (t : Bits (sender code s (pred+1)).width)

local notation "P" => Reader.program code s pred

theorem first_metadata :
    publicJobs ((P).firstJobs H t) = firstSources s ++ firstParents s := by
  have shape : shapeOf ((P).tape t) = s := tree_shape code s _
  obtain ⟨leaves,parents⟩ := firstMetadata H.image ((P).tape t)
  rw [shape] at leaves parents
  exact (List.map_append ..).trans (congrArg₂ List.append leaves parents)

theorem second_metadata : publicJobs ((P).secondJobs t) = secondOrder s := by
  have shape : shapeOf ((P).tape t) = s := tree_shape code s _
  exact (secondMetadata ((P).tape t)).trans (congrArg secondOrder shape)

theorem phases_gates (v : ℕ) (fits : Fits v s) (done : List Done) (wire : Transcript) :
    (UniformHonestIH.phase ((P).firstJobs H t) done wire).gates ≤ 109*(v+1)^2*s.ids.length ∧
      (UniformHonestIH.phase ((P).secondJobs t) done wire).gates ≤ 109*(v+1)^2*s.ids.length := by
  have first := first_metadata code s pred H t
  have second := second_metadata code s pred t
  obtain ⟨leaves,parents,secondFit⟩ := fits_jobs s fits
  have count (jobs : List Job) : (publicJobs jobs).length = jobs.length := List.length_map _
  have firstCount := (count ((P).firstJobs H t)).symm.trans
    ((congrArg List.length first).trans (phase_job_counts s).1)
  have secondCount := (count ((P).secondJobs t)).symm.trans
    ((congrArg List.length second).trans (phase_job_counts s).2)
  constructor
  · rw [← firstCount]
    apply UniformHonestIH.phase_gates
    intro j mem
    have valid : (j.id,j.spec) ∈ publicJobs ((P).firstJobs H t) :=
      List.mem_map_of_mem mem
    rw [first,List.mem_append] at valid
    exact valid.elim (leaves _) (parents _)
  · rw [← secondCount]
    apply UniformHonestIH.phase_gates
    intro j mem
    apply secondFit (j.id,j.spec)
    rw [← second]
    exact List.mem_map_of_mem mem

end ExactSchedule

/-- Every actual branch and threshold uses the same polynomial gate
envelope. The job lists here are generated from the private tape. -/
theorem native_phases_gates {n d pred : ℕ} (θ : Grid n (pred+1)) (h : output n 0 < n)
    (H : HonestOpening.Primitives)
    (t : Bits (sender (pad (m := n) (inputWidth n d)) (tree d θ h (Nat.zero_lt_succ _)) (pred+1)).width)
    (done : List Done) (wire : Transcript) :
    let s := tree d θ h (Nat.zero_lt_succ _)
    let P := Reader.program (pad (m := n) (inputWidth n d)) s pred
    (UniformHonestIH.phase (P.firstJobs H t) done wire).gates ≤ phaseBudget n (pred+1) d ∧
      (UniformHonestIH.phase (P.secondJobs t) done wire).gates ≤ phaseBudget n (pred+1) d := by
  dsimp only
  have meter := phases_gates (pad (m := n) (inputWidth n d)) (tree d θ h (Nat.zero_lt_succ _)) pred H t
    (nodeWidthBound n (pred+1) d) (tree_fits θ h (Nat.zero_lt_succ _)) done wire
  have size := Nat.mul_le_mul_left (109*(nodeWidthBound n (pred+1) d+1)^2)
    (tree_jobs_le (d := d) θ h (Nat.zero_lt_succ _))
  exact ⟨meter.1.trans size,meter.2.trans size⟩

/-- The checked sender gates have one polynomial bound from the paper's
width and tree-size parameters, independent of all tapes and transcripts. -/
theorem phaseBudget_polynomial {F : NativeTargetHash.Family} {d : ℕ → ℕ}
    (hash : ∃ c k : ℕ, ∀ n, F.input n ≤ c*(n+1)^k)
    (image : ∃ c k : ℕ, ∀ n, d n ≤ c*(n+1)^k) :
    ∃ c k : ℕ, ∀ n, phaseBudget n (F.width n) (d n) ≤ c*(n+1)^k := by
  let add := @OwfCommit.HonestTapeCost.Poly.add
  let mul := @OwfCommit.HonestTapeCost.Poly.mul
  let pow := @OwfCommit.HonestTapeCost.Poly.pow
  let mono := @OwfCommit.HonestTapeCost.Poly.mono
  let constant := OwfCommit.HonestTapeCost.Poly.constant
  have base : Poly (fun n => n+1) := ⟨1,1,by simp⟩
  have parameter : Poly (fun n => n) := mono base Nat.le_succ
  have root : Poly F.width := mono (mul parameter hash) fun n =>
    Nat.mul_le_mul_right _ (ShiftedTargetHash.compressionCopies_le (F.compresses n))
  have v : Poly (fun n => nodeWidthBound n (F.width n) (d n)) :=
    add (add (add parameter image) (mul (constant 7) parameter)) (mul root parameter)
  have J : Poly (fun n => treeJobBound n (F.width n)) :=
    add (constant 1) (mul (mul (constant 16) root) (pow base 3))
  exact mul (mul (constant 109) (pow (add v (constant 1)) 2)) J

section ProtocolGrid

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ}
  (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)

private abbrev A := ProtocolGrid.schedule K f

/-- Specialize the kernel budget to a component of the actual public
calendar. The bound is independent of the selected threshold. -/
theorem scheduled_phases_gates (n : ℕ) (h : output n 0 < n)
    (i : Fin ((A K f).componentsPred n+1))
    (t : Bits (sender (pad (m := n) (inputWidth n (d n))) (ExchangeGrammar.shapeAt K f n h i)
      (ProtocolGrid.rootPred F n+1)).width)
    (done : List Done) (wire : Transcript) :
    let s := ExchangeGrammar.shapeAt K f n h i
    let P := Reader.program (pad (m := n) (inputWidth n (d n))) s (ProtocolGrid.rootPred F n)
    (UniformHonestIH.phase (P.firstJobs ((A K f).primitives n) t) done wire).gates ≤ phaseBudget n (F.width n) (d n) ∧
      (UniformHonestIH.phase (P.secondJobs t) done wire).gates ≤ phaseBudget n (F.width n) (d n) := by
  dsimp only
  have work := native_phases_gates (ProtocolGrid.thresholdAt K f n h i) h ((A K f).primitives n) t done wire
  simpa only [ExchangeGrammar.shapeAt,ProtocolGrid.rootWidth (F := F) h] using work

/-- The whole receiver tape, including the actual serialized key, is
polynomial once the external key representation has polynomial width. -/
theorem receiverTapePolynomial (R : PublicStop.Rule)
    (hash : Poly F.input) (image : Poly d) (key : Poly K.width) :
    Poly (fun n => (R.protocol (A K f).copies.protocol).receiverCoins n) := by
  let add := @OwfCommit.HonestTapeCost.Poly.add
  let mul := @OwfCommit.HonestTapeCost.Poly.mul
  let pow := @OwfCommit.HonestTapeCost.Poly.pow
  let mono := @OwfCommit.HonestTapeCost.Poly.mono
  let constant := OwfCommit.HonestTapeCost.Poly.constant
  have base : Poly (fun n => n+1) := ⟨1,1,by simp⟩
  have parameter : Poly (fun n => n) := mono base Nat.le_succ
  have root : Poly F.width := mono (mul parameter hash) fun n =>
    Nat.mul_le_mul_right _ (ShiftedTargetHash.compressionCopies_le (F.compresses n))
  have v : Poly (fun n => nodeWidthBound n (F.width n) (d n)) :=
    add (add (add parameter image) (mul (constant 7) parameter)) (mul root parameter)
  have J : Poly (fun n => treeJobBound n (F.width n)) :=
    add (constant 1) (mul (mul (constant 16) root) (pow base 3))
  have count : Poly (fun n => 8*(n+1)^6*(F.width n+1)) :=
    mul (mul (constant 8) (pow base 6)) (add root (constant 1))
  exact mono (mul count (add (add key (constant 1))
    (mul (constant 2) (mul (pow (mul (constant 7) v) 2) J))))
    (fun n => (HonestTapeCost.tape_bits_le K f R n).2)

end ProtocolGrid

end
end OwfCommit.UniformHonestCalendar
