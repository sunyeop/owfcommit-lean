import OwfCommit.Arguments.Provers.StreamWire
import OwfCommit.Arguments.Provers.ExternalPreparation

/-! The finite table of classical graph reports reachable before the
opening challenge. Each live streamed report has a classical table label. -/
namespace OwfCommit.NPReachableRows

open ClassicalInteraction ArgumentReduction RelationExecution ProverInstruments
open HamiltonianProtocol ProverResponseLaw
open scoped Classical
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.NPExternalPreparation.screen_cases from OwfCommit.Arguments.Provers.ExternalPreparation

/-- Data available to the classical controller after the full graph
commitment, on a quantum register of the specified dimension. -/
structure Row (C : Type) where
  statement : Message
  graph : GraphInstance
  repetition : ℕ
  commitments : Commitments graph.vertices
  control : C
  dim : ℕ

def toRow {C : Type} {P : BitProtocol} {n : ℕ} :
    Prepared ((d : ℕ) × (C × State d)) P n → Option (Row C)
  | .live x G j t ⟨d,c,_⟩ => some ⟨x,G,j,t,c,d⟩
  | _ => none

variable {K : ReductionModel} {R : Relation} (U : Family R) (D : WitnessPreservingReduction K R)
  (A : U.Program) (P : BitProtocol) (n : ℕ)
  (gens : U.Program → ℕ → NPGenerator.Generator R)

local notation "I" => NPGenerator.install U gens
local notation "Rows" => Row (U.Control A n)
local notation "Prepared₀" => Prepared (U.machines.Memory A n) P n

/-- A classical row is registered when some live original report has
exactly these classical fields. Different conditional states can coalesce. -/
def rows : Set Rows := Option.some ⁻¹' (toRow '' (before I D A P n).support)

theorem rows_finite : (rows U D A P n gens).Finite := by
  unfold rows
  apply ((before_finite I D A P n (gens A n).finite).image toRow).preimage
  intro a _ b _ same
  exact Option.some.inj same

/-- The table is fixed by the original experiment. Opening-time lookup
uses the observed row key and its selected public slot. -/
def table : Finset Rows := (rows_finite U D A P n gens).toFinset

abbrev Label (m : ℕ) := Fin m × ↥(table U D A P n gens)

theorem table_iff (row : Rows) : row ∈ table U D A P n gens ↔
    ∃ p : Prepared₀, p ∈ (before I D A P n).support ∧ toRow p = some row := by
  rw [table,(rows_finite U D A P n gens).mem_toFinset]
  rfl

/-- A live register has positive dimension because its state has trace one. -/
theorem dim_pos (row : Rows) (registered : row ∈ table U D A P n gens) : 0 < row.dim := by
  obtain ⟨p,_,reports⟩ := (table_iff U D A P n gens row).mp registered
  cases p with
  | fallback => cases reports
  | abort => cases reports
  | live x G j t memory =>
    obtain ⟨d,c,ρ⟩ := memory
    have same : (⟨x,G,j,t,c,d⟩ : Rows) = row := Option.some.inj reports
    subst row
    change 0 < d
    by_contra! zero
    have dim : d = 0 := Nat.eq_zero_of_le_zero zero
    subst d
    have norm := ρ.normalized
    simp [Matrix.trace] at norm

def lookup {m : ℕ} (slot : Fin m) (row : Rows) : Option (Label U D A P n gens m) :=
  if h : row ∈ table U D A P n gens then some (slot,⟨row,h⟩) else none

theorem lookup_some {m : ℕ} (slot : Fin m) (row : Rows) (mem : row ∈ table U D A P n gens) :
    lookup U D A P n gens slot row = some (slot,⟨row,mem⟩) := by
  unfold lookup
  exact dite_eq_left mem

private theorem forgetLive_some {o : Option Prepared₀} {p : Prepared₀}
    (h : NPPreEdge.forgetLive o = some p) : o = some p := by
  rcases o with _ | q
  · cases h
  · cases q <;> first | exact h | cases h

private theorem streamed_screen (valid : PublicStop.Rule) (rounds : 0 < P.rounds n) (slot : ℕ) (p : Prepared₀)
    (supported : some p ∈ (NPStreamWire.selected U D A P n valid gens slot).support) :
    p ∈ (before I D A P n).support ∧ NPSelectedWire.screen I A P n valid slot p = some p := by
  rw [NPStreamWire.selected_law U D A P n valid gens slot rounds,NPSelectedWire.selected_eq,
    PMF.map_comp,PMF.mem_support_map_iff] at supported
  obtain ⟨q,old,report⟩ := supported
  have read : NPSelectedWire.screen I A P n valid slot q = some p :=
    forgetLive_some U A P n (by simpa only [Function.comp_apply] using report)
  rcases OwfCommit.NPExternalPreparation.screen_cases I A P n valid slot q with dead | live
  · rw [dead] at read
    cases read
  · have same : q = p := Option.some.inj (live.symm.trans read)
    subst q
    exact ⟨old,read⟩

/-- A surviving streamed report is the same full prepared path as an
original report, so projecting its state away gives a registered row. -/
theorem mem (valid : PublicStop.Rule) (rounds : 0 < P.rounds n) (slot : ℕ) (p : Prepared₀) (row : Rows)
    (supported : some p ∈ (NPStreamWire.selected U D A P n valid gens slot).support)
    (projected : toRow p = some row) : row ∈ table U D A P n gens :=
  (table_iff U D A P n gens row).mpr ⟨p,(streamed_screen U D A P n gens valid rounds slot p supported).1,projected⟩

theorem mem_live (valid : PublicStop.Rule) (rounds : 0 < P.rounds n) (slot : ℕ)
    (x : Message) (G : GraphInstance) (j : ℕ) (t : Commitments G.vertices) {d : ℕ}
    (c : U.Control A n) (ρ : State d)
    (supported : some (.live x G j t ⟨d,c,ρ⟩) ∈ (NPStreamWire.selected U D A P n valid gens slot).support) :
    (⟨x,G,j,t,c,d⟩ : Rows) ∈ table U D A P n gens :=
  mem U D A P n gens valid rounds slot _ _ supported rfl

/-- A surviving streamed path used a real edge at the designated slot. -/
theorem edge_live (valid : PublicStop.Rule) (rounds : 0 < P.rounds n) (slot : ℕ)
    (x : Message) (G : GraphInstance) (j : ℕ) (t : Commitments G.vertices) {d : ℕ}
    (c : U.Control A n) (ρ : State d)
    (supported : some (.live x G j t ⟨d,c,ρ⟩) ∈ (NPStreamWire.selected U D A P n valid gens slot).support) :
    ∃ e : Edge G.vertices, (edgeOrder G.vertices)[slot]? = some e := by
  have survived := (streamed_screen U D A P n gens valid rounds slot _ supported).2
  cases hit : (edgeOrder G.vertices)[slot]? with
  | none => simp [NPSelectedWire.screen,Prepared.graph,hit] at survived
  | some e => exact ⟨e,rfl⟩

end
end OwfCommit.NPReachableRows
