import V19OpeningCommonLayoutCore

/-! Terminal graph labels can be read from the addressed response report.
The spare coordinate and the unused environment suffix are checked before
the original observer runs. -/
namespace OwfCommit.V19OpeningTerminalDecode

open ArgumentReduction ClassicalInteraction GraphInteraction HamiltonianProtocol ProverInstruments
open ProverResponseLaw V19NPLocalResponse V19SharedOpeningProgram
open V19OpeningCommonLayout (width address Address inputCoord liveCoord liveRail)
open V19OpeningCommonLayoutCore (adaptiveAnswers adaptiveEnv adaptiveFit placement)
open V19OpeningCommonLayoutSemantic (coreDim coreInput coreOutput reachedEmbedding)
open V19OpeningCommonLayoutPadding (environment)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open private OwfCommit.V19OpeningCommonLayout.branchFlags
  OwfCommit.V19OpeningCommonLayout.liveRail_at from V19OpeningCommonLayout
open private OwfCommit.V19NPLocalResponse.responseWord_output
  OwfCommit.V19NPLocalResponse.constantLayout OwfCommit.V19NPLocalResponse.oneRow from V19NPLocalResponse

local notation "tag" => OwfCommit.V19OpeningCommonLayout.branchFlags

/-- Return the original measured outcome from the designated response sector. -/
def outcome {p d e : ℕ} (fit : d ≤ e) (b : Bool) (rail : Fin 2)
    (a : Fin (2^(width p e))) : Option (Fin (2^d)) :=
  let z := (address p e).symm a
  let env := (environment fit).symm z.1.2
  if z.2 = tag b ∧ z.1.1.2 = rail ∧ env.2 = 0 then some env.1 else none

@[simp] theorem outcome_live {p d e : ℕ} (fit : d ≤ e) (b : Bool) (r : Fin 2)
    (a : Fin (2^p*2^d)) : outcome fit b r (liveRail (p := p) fit b r a) =
      some (finProdFinEquiv.symm a).2 := by
  obtain ⟨⟨i,o⟩,rfl⟩ := finProdFinEquiv.surjective a
  rw [OwfCommit.V19OpeningCommonLayout.liveRail_at]
  simp [outcome]

@[simp] theorem outcome_input {p d e : ℕ} (fit : d ≤ e) (b : Bool) (r : Fin 2)
    (a : Fin (2^p)) : outcome fit b r (inputCoord p e a) = none := by
  change outcome fit b r (address p e (((a,0),0),(false,false))) = none
  cases b <;> simp [outcome,OwfCommit.V19OpeningCommonLayout.branchFlags]

theorem outcome_other {p d₀ d₁ e : ℕ} (f₀ : d₀ ≤ e) (f₁ : d₁ ≤ e)
    (b b' : Bool) (different : b ≠ b') (r r' : Fin 2) (a : Fin (2^p*2^d₁)) :
    outcome f₀ b r (liveRail (p := p) f₁ b' r' a) = none := by
  obtain ⟨⟨i,o⟩,rfl⟩ := finProdFinEquiv.surjective a
  rw [OwfCommit.V19OpeningCommonLayout.liveRail_at]
  cases b <;> cases b' <;> simp_all [outcome,OwfCommit.V19OpeningCommonLayout.branchFlags]

section History

set_option allowUnsafeReducibility true in
attribute [local reducible] V19NPGenerator.install V19SharedOpeningProgram.uniformFamily
  ProverInstruments.Family.machines

variable {R : Relation} (A : Program R) (P : BitProtocol) (n p : ℕ)
  (x : Message) (G : GraphInstance) (j : ℕ) (t : Commitments G.vertices) (c : Message) (ρ : State (2^p))

local notation "U" => V19NPGenerator.install (uniformFamily R) uniformGenerators
local notation "history" => (Prepared.live x G j t ⟨2^p,c,ρ⟩ : Prepared ((U).machines.Memory A n) P n)
local notation "answer" b => adaptivePhysical A.toHardware n (2^p) (Query.answer n ⟨x,G,j,t,c,2^p⟩ b)
local notation "W" => adaptiveAnswers A n p x G j t c
local notation "fit" => adaptiveFit A n p x G j t c
local notation "phys" => placement W fit
local notation "sem" => reachedEmbedding A P n x G j t c ρ
local notation "out[" b "]" => V19OpeningSourceResponse.placedCoord A P n x G j t c ρ b

def report (b : Bool) (i : Fin (2^(W b).env)) : Message :=
  (V19SharedOpening.report (guarded A.observer) n (answer b).2 i).elim [] Prod.fst

def word (b : Bool) (rail : Fin 2) (a : Fin (2^(width p (adaptiveEnv A n p x G j t c)))) : Message :=
  (outcome (fit b) b rail a).elim [] (report A n p x G j t c b)

@[simp] theorem semantic_report (b : Bool) (a : Fin (2^p * 2^(W b).env)) :
    responseWord history b (out[b] a) = report A n p x G j t c b (finProdFinEquiv.symm a).2 := by
  obtain ⟨⟨i,o⟩,rfl⟩ := finProdFinEquiv.surjective a
  let L := response U A P n b history
  let z : Fin L.outDim :=
    V19OpeningSourceResponse.liveCoord (answer b).1
      (V19SharedOpening.report (guarded A.observer) n (answer b).2) (finProdFinEquiv (i,o))
  change responseWord history b (outCoord history b z) = _
  refine (OwfCommit.V19NPLocalResponse.responseWord_output history b z).trans ?_
  have z_eq : z = InstrumentDilation.coordinate L.action.instrument (i,some ⟨o,⟨0,by
    change 0 < 1
    decide⟩⟩) :=
    V19OpeningSourceResponse.liveCoord_at _ _ _ _
  change (L.read z).word = _
  rw [z_eq]
  rw [Response.read,Equiv.symm_apply_apply]
  change (((V19SharedOpening.report (guarded A.observer) n (answer b).2 o).map
    (fun z => (z.1,()))).elim [] Prod.fst) = _
  rw [Equiv.symm_apply_apply,report]
  cases V19SharedOpening.report (guarded A.observer) n (answer b).2 o <;> rfl

private theorem no_input (b : Bool) (i : Fin (2^p)) : initCoord history i ∉ Set.range (outCoord history b) := by
  rintro ⟨a,eq⟩
  cases b <;> cases finSumFinEquiv.injective eq

private theorem no_other (b b' : Bool) (different : b ≠ b') (i : Fin (2^p * 2^(W b').env)) :
    out[b'] i ∉ Set.range (outCoord history b) := by
  rintro ⟨a,eq⟩
  cases b <;> cases b'
  · exact different rfl
  · cases finSumFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective eq))
  · cases finSumFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective eq))
  · exact different rfl

theorem word_common (b : Bool) (i : Fin (coreDim W)) :
    word A n p x G j t c b 0 (phys i) = responseWord history b (sem i) := by
  have input (a : Fin (2^p)) : phys (coreInput W a) = inputCoord p (adaptiveEnv A n p x G j t c) a :=
    congrArg (fun f => f a) (V19OpeningCommonLayoutCore.placement_input W fit)
  have semInput (a : Fin (2^p)) : sem (coreInput W a) = initCoord history a :=
    congrArg (fun f => f a) (V19OpeningCommonLayoutSemantic.reachedEmbedding_input A P n x G j t c ρ)
  have output (b' : Bool) (a : Fin (2^p*2^(W b').env)) :
      word A n p x G j t c b 0 (phys (coreOutput W b' a)) =
        responseWord history b (sem (coreOutput W b' a)) := by
    have hphys : phys (coreOutput W b' a) = liveCoord (fit b') b' a :=
      congrArg (fun f => f a) (V19OpeningCommonLayoutCore.placement_output W fit b')
    have hsem : sem (coreOutput W b' a) = out[b'] a :=
      congrArg (fun f => f a) (V19OpeningCommonLayoutSemantic.reachedEmbedding_output A P n x G j t c ρ b')
    rw [hphys,hsem]
    by_cases same : b = b'
    · subst b'
      rw [semantic_report A P n p x G j t c ρ b a,word,liveCoord,outcome_live]
      rfl
    · rw [word,liveCoord,outcome_other (fit b) (fit b') b b' same,Option.elim_none,
        responseWord,dite_eq_right (no_other A P n p x G j t c ρ b b' same a)]
  obtain ⟨a | a,rfl⟩ := finSumFinEquiv.surjective i
  · change word A n p x G j t c b 0 (phys (coreInput W a)) = responseWord history b (sem (coreInput W a))
    rw [input,semInput,word,outcome_input,Option.elim_none,
      responseWord,dite_eq_right (no_input A P n p x G j t c ρ b a)]
  · obtain ⟨a | a,rfl⟩ := finSumFinEquiv.surjective a
    · exact output false a
    · exact output true a

noncomputable section

def layout (m : ℕ) (b : Bool) : ResponseMeasurement.Layout (2^(width p (adaptiveEnv A n p x G j t c))) m where
  vertices _ := G.vertices
  graph _ := G.graph
  transcript _ := t
  slot _ s := (edgeOrder G.vertices)[s.val]?
  word := word A n p x G j t c b 0

theorem layout_common {m : ℕ} (b : Bool) (i : Fin (coreDim W)) :
    OwfCommit.V19NPLocalResponse.oneRow (layout A n p x G j t c m b) (phys i) =
      OwfCommit.V19NPLocalResponse.oneRow (responseLayout history m b) (sem i) := by
  simp only [OwfCommit.V19NPLocalResponse.oneRow,layout,responseLayout,
    OwfCommit.V19NPLocalResponse.constantLayout,word_common A P n p x G j t c ρ]
  rfl

end
end History
end OwfCommit.V19OpeningTerminalDecode
