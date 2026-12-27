import OwfCommit.Extraction.CHV.QueryStrategy

/-! The relation in the interactive-hashing experiment is evaluated on the
public label and one observed witness. Returning a witness uses only a
label comparison. No relation-membership query is made by the extractor. -/
namespace OwfCommit.CHVRelationGame

open InteractiveHashing NativeIHSource NativeSourcePair
open scoped Classical ENNReal
noncomputable section
set_option linter.unusedSimpArgs false

variable {Y W : Type} [DecidableEq Y]

abbrev PairReport (Y W : Type) := Option ((Y × W) × (Y × W))

def wins (rel : Y → W → Bool) : PairReport Y W → Bool
  | none => false
  | some (a,b) => decide (a.1 ≠ b.1) && rel a.1 a.2 && rel b.1 b.2

def extract (target : Y) : PairReport Y W → Option W
  | none => none
  | some (a,b) =>
    if a.1 = b.1 then none
    else if a.1 = target then some a.2
    else if b.1 = target then some b.2 else none

variable {Θ S : Type} {m k indices seeds fingerprints d u T sites padded estimates : ℕ}

abbrev Report := NativePairReadout.Readouts (Θ := Θ) (m := m) (k := k) (indices := indices)
  (seeds := seeds) (fingerprints := fingerprints) (d := d)

def encode (index : Fin indices ≃ Bits k) :
    Option (Report (Θ := Θ) (m := m) (k := k) (indices := indices) (seeds := seeds)
      (fingerprints := fingerprints) (d := d)) →
    PairReport (Bits (k+m)) (Θ × Observation seeds fingerprints)
  | some ⟨θ,τ,some a,some (b,obs)⟩ =>
    if a.valid && b.valid then
      some ((lookupIndex index τ a.index,(θ,a.observed)),(lookupIndex index τ b.index,(θ,obs)))
    else none
  | _ => none

theorem extract_encode (index : Fin indices ≃ Bits k) (target : Bits (k+m))
    (good : Θ → Bits (k+m) → Observation seeds fingerprints → Bool)
    (r : Option (Report (Θ := Θ) (m := m) (k := k) (indices := indices) (seeds := seeds)
      (fingerprints := fingerprints) (d := d))) :
    ((extract target (encode index r)).any fun w => good w.1 target w.2) =
      CHVLastStep.readyPairTest index target good r := by
  rcases r with _ | ⟨θ,τ,_ | a,_ | ⟨b,obs⟩⟩ <;> try rfl
  have inj := lookupIndex_injective index τ
  by_cases same : a.index = b.index
  · cases ha : a.valid <;> cases hb : b.valid <;>
      simp [encode,extract,CHVLastStep.readyPairTest,ha,hb,same]
  have diff := fun eq => same (inj eq)
  cases ha : a.valid <;> cases hb : b.valid <;>
    simp [encode,extract,CHVLastStep.readyPairTest,ha,hb,same,diff]
  by_cases first : lookupIndex index τ a.index = target
  · have last : lookupIndex index τ b.index ≠ target := fun h => diff (first.trans h.symm)
    simp [first,last,Ne.symm last]
  · by_cases last : lookupIndex index τ b.index = target <;> simp [first,last]

variable (P : NativeIHSource.Program Θ S u m k T sites padded d estimates seeds indices fingerprints)

def relation (y : Bits (k+m)) (w : Θ × Observation seeds fingerprints) : Bool :=
  decide (P.format.Good y w)

private theorem decideFalse (inst : Decidable False) : @decide False inst = false := by
  cases inst with
  | isTrue h => exact h.elim
  | isFalse _ => rfl

theorem wins_encode (r : Option (Report (Θ := Θ) (m := m) (k := k) (indices := indices)
    (seeds := seeds) (fingerprints := fingerprints) (d := d))) :
    wins (relation P) (encode P.index r) = P.openingScore r := by
  rcases r with _ | ⟨θ,τ,first,last⟩
  · rfl
  cases first with
  | none =>
    cases last <;> rw [Bool.eq_iff_iff] <;>
      simp [encode,wins,NativeIHSource.Program.openingScore,NativeIHSource.Program.OpeningPair.positive] <;> exact decideFalse _
  | some a =>
    rcases last with _ | ⟨b,obs⟩
    · rw [Bool.eq_iff_iff]
      simp [encode,wins,NativeIHSource.Program.openingScore,NativeIHSource.Program.OpeningPair.positive]
      exact decideFalse _
    · cases ha : a.valid <;> cases hb : b.valid <;>
        rw [Bool.eq_iff_iff] <;>
        simp [encode,wins,relation,NativeIHSource.Program.openingScore,
          NativeIHSource.Program.OpeningPair.positive,ha,hb,and_assoc]

end
end OwfCommit.CHVRelationGame
