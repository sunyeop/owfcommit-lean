import OwfCommit.Strings.External.SignalBase
import OwfCommit.Strings.External.SessionPositions

/-!
# Prefix sampling for a sender with a public initial control word

Condition on the one initial signal throughout this split. The live
session and the remaining suffix share the actual measured state.
-/
namespace OwfCommit.PublicLength

open StringCommitment (Sender Index Tape current coins batch session_run batch_add batch_succ)
open LengthSession (Sample remaining)
open SharedOpening (blankState)
open LengthTail (Length)
open TerminalCircuitPaths (finite)
open private OwfCommit.ProverResponseLaw.support_bind_finite from OwfCommit.Arguments.Graph.ProverResponseLaw

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 640000
set_option maxRecDepth 2700

variable {U : ℕ → ℕ} (P : BitProtocol) (A : Sender U) (n : ℕ) (s : Index U n)

def sample (i : Fin (U n)) : PMF (Sample P A n) :=
  (pastLaw P A n s i.val).bind fun x =>
    (coins P n).bind fun r =>
      (current P A n (P.rounds n) x r).map fun y => (x,r,y)

theorem sample_finite (i : Fin (U n)) : (sample P A n s i).support.Finite := by
  apply OwfCommit.ProverResponseLaw.support_bind_finite
  · exact finite _ _ [] _
  intro x
  apply OwfCommit.ProverResponseLaw.support_bind_finite
  · exact Set.toFinite _
  intro r
  rw [PMF.support_map]
  exact (finite _ _ [] _).image _

theorem sample_support (i : Fin (U n)) (t : Sample P A n) (ht : t ∈ (sample P A n s i).support) :
    t.1 ∈ (pastLaw P A n s i.val).support ∧
      t.2.2 ∈ (current P A n (P.rounds n) t.1 t.2.1).support := by
  obtain ⟨x,hx,h⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
  obtain ⟨r,_,h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact ⟨hx,hy⟩

theorem batch_split (i : Fin (U n)) (l : Length (U n) i.val) :
    batch P A n l.val (row A n s.val,blankState 0) =
      (sample P A n s i).bind (remaining P A n i l) := by
  have eq : batch P A n l.val (row A n s.val,blankState 0) =
      batch P A n (i.val+1 + (l.val-(i.val+1))) (row A n s.val,blankState 0) :=
    congrArg (fun j => batch P A n j (row A n s.val,blankState 0)) (Nat.add_sub_of_le l.property.1).symm
  rw [eq,batch_add,batch_succ,PMF.bind_bind,sample,PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext x
  rw [session_run,PMF.bind_bind,PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext r
  rw [PMF.bind_map,PMF.bind_map]
  rfl

end
end OwfCommit.PublicLength
