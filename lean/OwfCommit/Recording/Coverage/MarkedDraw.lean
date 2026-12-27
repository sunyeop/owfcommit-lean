import OwfCommit.Recording.Coverage.FirstHitContinuation
import OwfCommit.Recording.Coverage.RecordedSecond

/-! Terminal observations of the same first-hit execution at all copy indices.
Unmarked and aborted observations have no native terminal state. -/
namespace OwfCommit.MarkedDraw

open PrivateStopping RecordedFirstHit FirstHitContinuation BranchExecution
open KeyInjection RecordedRun NativeSenderOpening TwoPhaseCommitment ProverInstruments
open scoped Classical ENNReal
noncomputable section

variable {C : Circuit} (D : Recording C) (A : Schedule) (n : ℕ) (R : PublicStop.Rule)
  (choose : Predicate D A n) (active : Active A n)
variable {F : NativeTargetHash.Family} {W : ℕ}
  (slots : D.Memory → Fin (A.copies.count n) → Slots F n W) (i : Fin (A.copies.count n))

abbrev Joint := Tape A n × Snapshot D A n
abbrev Draw (W : ℕ) := Slots F n W × Tape A n × Option (Native (C := C) A n R)

def readSelected (t : Tape A n) : Selected D A n R → Draw (C := C) (F := F) A n R W
  | none => (fun _ => none,t,none)
  | some (h,p) => (slots h.emission.memory i,t,p)

def read (t : Tape A n) (s : Snapshot D A n) : Draw (C := C) (F := F) A n R W :=
  readSelected D A n R slots i t (project D A n R t i s)

def full : PMF (Joint D A n) :=
  (PMF.uniformOfFintype (Tape A n)).bind fun t =>
    (RecordedFirstHit.run D A n R choose t ((R.protocol A.copies.protocol).rounds n) active).map (t,·)

def fixed (t : Tape A n) : PMF (Draw (C := C) (F := F) A n R W) :=
  (RecordedFirstHit.run D A n R choose t ((R.protocol A.copies.protocol).rounds n) active).map
    (read D A n R slots i t)

def fair : PMF (Draw (C := C) (F := F) A n R W) :=
  (PMF.uniformOfFintype (Tape A n)).bind (fixed D A n R choose active slots i)

theorem fair_eq_map : fair D A n R choose active slots i =
    (full D A n R choose active).map (fun u => read D A n R slots i u.1 u.2) := by
  simp only [full,fair,PMF.map_bind,PMF.map_comp,Function.comp_def]
  rfl

def forced (b : Bool) : PMF (Draw (C := C) (F := F) A n R W) :=
  (PMF.uniformOfFintype (Coins A n i)).bind fun z => fixed D A n R choose active slots i (force A n i b z)

theorem fair_mixture : fair D A n R choose active slots i = (PMF.uniformOfFintype Bool).bind
    (forced D A n R choose active slots i) := by
  rw [fair,← PermutationDecoder.map_uniform (coinLayout A n i).symm,PMF.bind_map,
    NativeTape.Reader.uniform_pair,PMF.bind_bind]
  simp only [PMF.bind_map,Function.comp_def,force_is_layout]
  rfl

private theorem finite_map {X Y : Type} {p : PMF X} (hp : p.support.Finite) (f : X → Y) :
    (p.map f).support.Finite := by rw [PMF.support_map]; exact hp.image _
private theorem finite_bind {X Y : Type} {p : PMF X} {f : X → PMF Y} (hp : p.support.Finite)
    (hf : ∀ x ∈ p.support, (f x).support.Finite) : (p.bind f).support.Finite := by
  rw [PMF.support_bind]; exact hp.biUnion hf
private theorem finite_pure {X : Type} (x : X) : (PMF.pure x).support.Finite := by
  rw [PMF.support_pure]; exact Set.finite_singleton _
private theorem finite_action {M : Type} {d : ℕ} (a : Action M d) (s : State d) :
    (a.run s).support.Finite := finite_map (Set.toFinite _) _

theorem frozen_finite (t : Tape A n) (j : ℕ) :
    (RecordedFirstHit.run D A n R choose t j active).support.Finite := by
  induction j with
  | zero => exact finite_pure _
  | succ j ih =>
    apply finite_bind ih
    rintro ⟨_ | p,_ | h⟩ _
    · exact finite_pure _
    · exact finite_pure _
    · exact finite_map (finite_emissions D j p) _
    · exact finite_map (finite_action _ _) _

theorem full_finite : (full D A n R choose active).support.Finite :=
  finite_bind (Set.toFinite _) fun t _ => finite_map (frozen_finite D A n R choose active t _) _

theorem fair_finite : (fair D A n R choose active slots i).support.Finite := by
  rw [fair_eq_map]
  exact finite_map (full_finite D A n R choose active) _

def index : letI := (fair_finite D A n R choose active slots i).fintype
    Fin (Fintype.card (fair D A n R choose active slots i).support) ≃
      (fair D A n R choose active slots i).support :=
  letI := (fair_finite D A n R choose active slots i).fintype
  (Fintype.equivFin _).symm

private abbrev ok (t : Tape A n) (p : Row D) :=
  SenderKey.Answered (R.protocol A.copies.protocol) n t p.transcript

private theorem answer_ok (t : Tape A n) (p : Row D) (hp : ok D A n R t p)
    (e : Emission D) {q : Row D}
    (ans : answer D n R p.transcript e (wire A n R t p.transcript e.digest) = some q) :
    ok D A n R t q := by
  dsimp only [answer] at ans
  split at ans
  · cases ans
    exact hp.exchange e.digest
  · contradiction

theorem frozen_answered (t : Tape A n) (j : ℕ) {s : Snapshot D A n}
    (hs : s ∈ (RecordedFirstHit.run D A n R choose t j active).support)
    {p : Row D} (live : s.row = some p) : ok D A n R t p := by
  induction j generalizing s p with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hs
    cases live
    intro k h
    exact (Nat.not_lt_zero k h).elim
  | succ j ih =>
    obtain ⟨old,hold,step⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
    rcases old with ⟨_ | before,_ | mark⟩
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp step
      cases live
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp step
      cases live
    · obtain ⟨out,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp step
      cases out with
      | none => cases live
      | some e =>
        simp only [search] at live
        cases ans : answer D n R before.transcript e (wire A n R t before.transcript e.digest) with
        | none => simp [ans] at live
        | some after =>
          have valid := answer_ok D A n R t before (ih hold rfl) e ans
          simp only [ans] at live
          repeat' split at live
          all_goals cases live
          all_goals exact valid
    · obtain ⟨out,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp step
      cases out with
      | none => cases live
      | some out =>
        rcases out with ⟨m,c,ρ⟩
        exact answer_ok D A n R t before (ih hold rfl) ⟨m,c,ρ,mark.emission.memory⟩ live

theorem read_tape (t : Tape A n) (s : Snapshot D A n) : (read D A n R slots i t s).2.1 = t := by
  unfold read readSelected
  split <;> rfl

theorem fair_answered {saved : Slots F n W} {t : Tape A n} {p : Native (C := C) A n R}
    (hs : (saved,t,some p) ∈ (fair D A n R choose active slots i).support) :
    p.tape = t ∧ SenderKey.Answered (R.protocol A.copies.protocol) n t p.transcript := by
  obtain ⟨r,_,hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
  obtain ⟨s,live,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
  have tapeEq := (read_tape D A n R slots i r s).symm.trans (congrArg (fun u => u.2.1) eq)
  subst r
  change read D A n R slots i t s = (saved,t,some p) at eq
  unfold read readSelected project at eq
  cases h : atCopy D A n i s with
  | none => simp [h] at eq
  | some mark =>
    cases row : s.row with
    | none => simp [h,senderPosition,row] at eq
    | some q =>
      have same : (⟨t,q.transcript,q.control,q.state⟩ : Native (C := C) A n R) = p := by
        simpa only [h,Option.map_some,senderPosition,row,Prod.mk.injEq,true_and,and_true,Option.some.injEq]
          using (congrArg (fun u => u.2.2) eq)
      subst p
      exact ⟨rfl,frozen_answered D A n R choose active t _ live row⟩

theorem forced_supported (b : Bool) {u : Draw (C := C) (F := F) A n R W}
    (hu : u ∈ (forced D A n R choose active slots i b).support) :
    u ∈ (fair D A n R choose active slots i).support ∧
      (A.setup n).branch (A.copies.receiverTape n u.2.1 i) = b := by
  refine ⟨?_,?_⟩
  · rw [fair_mixture]; exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨b,by simp,hu⟩
  · obtain ⟨z,_,h⟩ := (PMF.mem_support_bind_iff _ _ _).mp hu
    obtain ⟨s,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    rw [read_tape]
    exact (force_read A n i b z).2.1

end
end OwfCommit.MarkedDraw
