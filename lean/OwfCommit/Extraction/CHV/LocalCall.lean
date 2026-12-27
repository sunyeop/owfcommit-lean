import OwfCommit.Extraction.CHV.SeededCall
import OwfCommit.Extraction.CHV.SourceControl

/-! Replicate the logical CHV circuit for a report across its physical
spectators. Each original fine history remains in the output as a basis
index, but neither endpoint nor its continuation can select a circuit by
that index. -/
namespace OwfCommit.CHVLocalCall

open TerminalWitness NativeSourceInversion CHVSourceControl CHVSeededCall
open HeavyParentInstrument
open scoped Classical
noncomputable section

variable {Y : Type} {m : ℕ}
  {n d contexts range : ℕ} (cut : Fin contexts → Fin n) (law : PMF (Fin contexts))
  (f : Bits n → Bits d) (h : ThresholdParameters.output n 0 < n) (F : Fingerprints d range)
  (v : (TreeSourceExtraction.schedule (d := d) cut law).Context)

abbrev Logical :=
  CHVSeededCall.Code (cut := cut) (law := law) (f := f) (normal := h) (F := F) (v := v) (Fin m)

/-- A circuit per live classical report. There is no circuit input for
the inaccessible Kraus labels or purification register. -/
abbrev Local (_P : Program Y m) (valid : Y → Bool)
    (cut : Fin contexts → Fin n) (law : PMF (Fin contexts))
    (f : Bits n → Bits d) (h : ThresholdParameters.output n 0 < n) (F : Fingerprints d range)
    (v : (TreeSourceExtraction.schedule (d := d) cut law).Context) :=
  (y : Y) → valid y = true → Logical (m := m) cut law f h F v

private def allAbort : Logical (m := m) cut law f h F v where
  histories := 0
  aborts := m
  branches := Fin.elim0
  evolve := relabel (Equiv.sumEmpty _ _).symm

variable {cut law f h F v}
  (P : Program Y m) (r : ℕ) (valid : Y → Bool)
  (parts : Local P valid cut law f h F v)

/-- A missing or invalid native report only copies its input into the
abort register. In particular it can never instantiate a live circuit. -/
def callAt : Option Y → Logical (m := m) cut law f h F v
  | none => allAbort cut law f h F v
  | some y => if ok : valid y = true then parts y ok else allAbort cut law f h F v

@[simp] theorem callAt_live (y : Y) (ok : valid y = true) :
    callAt P valid parts (some y) = parts y ok := by simp [callAt, ok]

theorem callAt_stopped (tag : Option Y) (stop : tag.any valid = false) :
    callAt P valid parts tag = allAbort cut law f h F v := by
  cases tag with
  | none => rfl
  | some y =>
    change valid y = false at stop
    simp [callAt, stop]

local notation "at₀" => (callAt P valid parts)
local notation "tag" => (report P r)

abbrev LocalInput (u : Hidden P r) := Unseeded (at₀ (tag u)).branches (at₀ (tag u)).aborts
abbrev AbortPath := Σ u : Hidden P r, Fin (at₀ (tag u)).aborts
abbrev LivePath := Σ u : Hidden P r, Fin (at₀ (tag u)).histories

def liveIndex : LivePath P r valid parts ≃ Fin (Fintype.card (LivePath P r valid parts)) :=
  Fintype.equivFin _

def abortIndex : AbortPath P r valid parts ≃ Fin (Fintype.card (AbortPath P r valid parts)) :=
  Fintype.equivFin _

/-- Every global live index names one hidden spectator and one logical
history. Its actual branch is obtained solely from the reported data. -/
def branches (j : Fin (Fintype.card (LivePath P r valid parts))) :
    Branch cut law f h F v :=
  let q := (liveIndex P r valid parts).symm j
  (at₀ (tag q.1)).branches q.2

theorem branch_eq (u : Hidden P r) (j : Fin (at₀ (tag u)).histories) :
    branches P r valid parts (liveIndex P r valid parts ⟨u,j⟩) = (at₀ (tag u)).branches j := by
  unfold branches
  rw [Equiv.symm_apply_apply]

theorem branch_same_report (u u' : Hidden P r) (same : tag u = tag u')
    (j : Fin (at₀ (tag u)).histories) :
    branches P r valid parts (liveIndex P r valid parts ⟨u,j⟩) =
      branches P r valid parts
        (liveIndex P r valid parts ⟨u',Fin.cast (congrArg (fun t => (at₀ t).histories) same) j⟩) := by
  rw [branch_eq, branch_eq]
  have compare (t t' : Option Y) (same : t = t') (j : Fin (at₀ t).histories) :
      (at₀ t).branches j =
        (at₀ t').branches (Fin.cast (congrArg (fun a => (at₀ a).histories) same) j) := by
    subst t'
    rfl
  exact compare (tag u) (tag u') same j

private def liveLayout :
    (Σ q : LivePath P r valid parts, Fin ((at₀ (tag q.1)).branches q.2).inputs) ≃
      (Σ j, Fin (branches P r valid parts j).inputs) :=
  (Equiv.sigmaCongrLeft
    (β := fun q : LivePath P r valid parts => Fin ((at₀ (tag q.1)).branches q.2).inputs)
    (liveIndex P r valid parts).symm).symm

/-- Only relabel the complete collection of local abort and live
coordinates. Both alternatives retain the hidden spectator exactly. -/
def layout :
    CHVSourceControl.Output (B := fun t => Unseeded (at₀ t).branches (at₀ t).aborts) P r ≃
      Unseeded (branches P r valid parts) (Fintype.card (AbortPath P r valid parts)) :=
  (Equiv.sigmaSumDistrib _ _).trans
    (Equiv.sumCongr (abortIndex P r valid parts)
      ((Equiv.sigmaAssoc (fun u j => Fin ((at₀ (tag u)).branches j).inputs)).symm.trans
        (liveLayout P r valid parts)))

/-- The physical prefix with the actual source preparation layout. The
seeded call automatically inserts fresh fingerprint seeds on the live
rails and supplies its own product proof. -/
def code : Code (cut := cut) (law := law) (f := f) (normal := h) (F := F) (v := v)
    (NativeInput P r) where
  histories := Fintype.card (LivePath P r valid parts)
  aborts := Fintype.card (AbortPath P r valid parts)
  branches := branches P r valid parts
  evolve := intoLayout P r (fun t => (at₀ t).evolve) (layout P r valid parts)

theorem wire_eq (u : Hidden P r) (j : Fin (at₀ (tag u)).histories) :
    (code P r valid parts).call.wire (liveIndex P r valid parts ⟨u,j⟩) =
      ((at₀ (tag u)).branches j).wire :=
  congrArg Branch.wire (branch_eq P r valid parts u j)

theorem evolve_coordinate (ψ : State (NativeInput P r)) (u : Hidden P r)
    (b : LocalInput P r valid parts u) :
    (code P r valid parts).evolve ψ (layout P r valid parts ⟨u,b⟩) =
      (at₀ (tag u)).evolve (WithLp.toLp 2 fun s => ψ (coordinates P r (u,s))) b :=
  intoLayout_coordinate P r (fun t => (at₀ t).evolve) (layout P r valid parts) ψ u b

theorem layout_abort (u : Hidden P r) (a : Fin (at₀ (tag u)).aborts) :
    layout P r valid parts ⟨u, .inl a⟩ = .inl (abortIndex P r valid parts ⟨u,a⟩) := rfl

theorem evolve_abort (ψ : State (NativeInput P r)) (u : Hidden P r) (a : Fin (at₀ (tag u)).aborts) :
    (code P r valid parts).evolve ψ (.inl (abortIndex P r valid parts ⟨u,a⟩)) =
      (at₀ (tag u)).evolve (WithLp.toLp 2 fun s => ψ (coordinates P r (u,s))) (.inl a) :=
  evolve_coordinate P r valid parts ψ u (.inl a)

/-- Reindex a live logical coordinate without changing its amplitude. -/
def liveSlot (u : Hidden P r) (j : Fin (at₀ (tag u)).histories) (i : Fin ((at₀ (tag u)).branches j).inputs) :
    Σ j, Fin (branches P r valid parts j).inputs :=
  liveLayout P r valid parts ⟨⟨u,j⟩,i⟩

theorem liveSlot_index (u : Hidden P r) (j : Fin (at₀ (tag u)).histories)
    (i : Fin ((at₀ (tag u)).branches j).inputs) :
    (liveSlot P r valid parts u j i).1 = liveIndex P r valid parts ⟨u,j⟩ := by
  apply (liveIndex P r valid parts).symm.injective
  have index := congrArg Sigma.fst
    ((liveLayout P r valid parts).symm_apply_apply ⟨⟨u,j⟩,i⟩)
  exact index.trans ((liveIndex P r valid parts).symm_apply_apply ⟨u,j⟩).symm

theorem layout_live (u : Hidden P r) (j : Fin (at₀ (tag u)).histories)
    (i : Fin ((at₀ (tag u)).branches j).inputs) :
    layout P r valid parts ⟨u, .inr ⟨j,i⟩⟩ = .inr (liveSlot P r valid parts u j i) := rfl

/-- Only the sender slice is passed to the public report's logical
prefix. The original fine record and reference are used solely to
address the unchanged spectator slot. -/
theorem evolve_live (ψ : State (NativeInput P r)) (u : Hidden P r)
    (j : Fin (at₀ (tag u)).histories) (i : Fin ((at₀ (tag u)).branches j).inputs) :
    (code P r valid parts).evolve ψ (.inr (liveSlot P r valid parts u j i)) =
      (at₀ (tag u)).evolve (WithLp.toLp 2 fun s => ψ (coordinates P r (u,s))) (.inr ⟨j,i⟩) :=
  evolve_coordinate P r valid parts ψ u (.inr ⟨j,i⟩)

theorem seeded_live (ψ : State (NativeInput P r)) (u : Hidden P r)
    (j : Fin (at₀ (tag u)).histories) (i : Fin ((at₀ (tag u)).branches j).inputs)
    (g : Fin F.experiment.seeds) :
    let p := liveSlot P r valid parts u j i
    (code P r valid parts).call.evolve ψ (.inr ⟨p.1,finProdFinEquiv (p.2,g)⟩) =
      (at₀ (tag u)).evolve (WithLp.toLp 2 fun s => ψ (coordinates P r (u,s))) (.inr ⟨j,i⟩) *
        CHVFreshWitness.seedVector F.experiment.seedMass g := by
  let K := code P r valid parts
  let p := liveSlot P r valid parts u j i
  exact (append_live K.branches K.aborts (K.evolve ψ) p.1 p.2 g).trans
    (congrArg (· * CHVFreshWitness.seedVector F.experiment.seedMass g)
      (evolve_live P r valid parts ψ u j i))

theorem stopped_no_live (u : Hidden P r) (stop : (tag u).any valid = false) :
    (at₀ (tag u)).histories = 0 := by
  rw [callAt_stopped P valid parts (tag u) stop]
  rfl

private theorem allAbort_coordinate
    (K : Logical (m := m) cut law f h F v) (stopped : K = allAbort cut law f h F v)
    (ψ : State (Fin m)) (u : Fin m) :
    K.evolve ψ (.inl (Fin.cast (congrArg Code.aborts stopped).symm u)) = ψ u := by
  subst K
  rfl

/-- An invalid history is copied into the global abort basis with its
original amplitude, including the native sender and reference indices. -/
theorem stopped_evolve (ψ : State (NativeInput P r)) (u : Hidden P r) (stop : (tag u).any valid = false)
    (s : Fin m) :
    let a := Fin.cast (congrArg Code.aborts (callAt_stopped P valid parts (tag u) stop)).symm s
    (code P r valid parts).evolve ψ (.inl (abortIndex P r valid parts ⟨u,a⟩)) =
      ψ (coordinates P r (u,s)) := by
  let stopped := callAt_stopped P valid parts (tag u) stop
  exact (evolve_abort P r valid parts ψ u _).trans
    (allAbort_coordinate _ stopped (WithLp.toLp 2 fun j => ψ (coordinates P r (u,j))) s)

end
end OwfCommit.CHVLocalCall
