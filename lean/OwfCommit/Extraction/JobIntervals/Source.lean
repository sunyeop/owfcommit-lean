import OwfCommit.Extraction.JobIntervals.Law

/-! Shape and absolute times of the prefix and suffix of a selected
source. The slot is counted in the protocol's original wire schedule. -/
namespace OwfCommit.SourceJobSource

open ClassicalInteraction NativeTape.Reader NativeTreeProtocol NativeHonestTree
open PublicHashKey (Index)
open ProtectedMiss (sitesAt)
open SelectedSourceIH (copyStart jobClock jobs)
open TreeSourceExtraction (pivots)
open ThresholdParameters (output)
open SourceJob (Sized plan)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open private OwfCommit.ProtectedMiss.regular_spec from OwfCommit.Recording.Coverage.ProtectedMiss

attribute [local irreducible] ProtocolGrid.schedule

theorem span {work : Jobs} {m w : ℕ} (H : Sized work m w) :
    clock work = work.length * (2*m) := by
  induction work with
  | nil => simp [clock]
  | cons a work ih =>
    have first := (H a (by simp)).1
    have tail := ih (fun x h => H x (List.mem_cons_of_mem _ h))
    rw [List.length_cons,Nat.succ_mul,← tail]
    simp only [clock,List.map_cons,List.sum_cons,NodeSpec.rounds,first]
    exact Nat.add_comm _ _

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d) (n : ℕ)
    (normal : (ProtocolGrid.schedule I.wire f).normal n = true)
    (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n)) (site : Fin (sitesAt I f n))

local notation "S" => jobs I.wire f n normal i
local notation "m" => pivots n (d n)
local notation "w" => output n 0

theorem sized : Sized S m w := by
  rintro ⟨id,N⟩ h
  obtain ⟨l,member,found⟩ := List.mem_flatten.mp h
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp member
  have eq := OwfCommit.ProtectedMiss.regular_spec _ _ _ found
  simp only [eq]
  exact ⟨rfl,rfl⟩

theorem count : (S).length = sitesAt I f n :=
  ProtectedMiss.source_count I f n i normal

theorem prior : Sized ((S).take site.val) m w := by
  intro a h
  exact sized I f n normal i a (List.mem_of_mem_take h)

theorem later : Sized ((S).drop (site.val+1)) m w := by
  intro a h
  exact sized I f n normal i a (List.mem_of_mem_drop h)

theorem before_length : ((S).take site.val).length = site.val := by
  rw [List.length_take,count,Nat.min_eq_left site.isLt.le]

theorem after_length : ((S).drop (site.val+1)).length = sitesAt I f n - (site.val+1) := by
  rw [List.length_drop,count]

def selected := copyStart I.wire f n i + site.val * (2*m)
def resumed := selected I f n i site + 2*m

theorem selected_eq : jobClock I.wire f n i ((S).take site.val) = selected I f n i site := by
  unfold jobClock selected
  rw [span (prior I f n normal i site),before_length]

end
end OwfCommit.SourceJobSource
