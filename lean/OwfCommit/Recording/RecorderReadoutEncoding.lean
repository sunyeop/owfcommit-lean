import OwfCommit.Recording.RecorderCommonProbe

/-!
# Encoding terminal observations without changing their branches

The encoding distinguishes an abort before root preparation from a failed opening at a known
root. Equality of the branch maps suffices even when the two instruments use different Kraus
representations.
-/
namespace OwfCommit.RecorderReadoutEncoding

open ClassicalInteraction RecorderInstrument RecorderMarginals SourceRootReadout
open scoped Classical
noncomputable section

variable {Ω E A X S : Type} [Fintype Ω] [Fintype E] [Fintype A] [Fintype X] [Fintype S]
  {d r roots outputs : ℕ}

/-- The wire codec preserves the outer abort. A root reached successfully
still has a label when the terminal witness trial fails. -/
def encodedLabel (e : Option Ω ≃ Fin roots) (b : (Ω × Option X) ≃ Fin outputs)
    (z : Fin roots × Option X) : Option (Fin outputs) :=
  (RecorderCommonProbe.label (e.symm z.1,z.2)).map b

omit [Fintype Ω] [Fintype X] in
@[simp] theorem encodedLabel_apply (e : Option Ω ≃ Fin roots) (b : (Ω × Option X) ≃ Fin outputs)
    (ω : Option Ω) (x : Option X) :
    encodedLabel e b (e ω,x) = (RecorderCommonProbe.label (ω,x)).map b := by
  simp only [encodedLabel, Equiv.symm_apply_apply]

/-- Reindexing the actual terminal labels transports its CP branches.
Only the branch maps after a successful estimate are needed. -/
theorem terminalProbe_encode {Y Z : Type} [Fintype Y] [Fintype Z] (b : Y ≃ Z)
    (estimate : Instrument (Option S) d) (I : Instrument Y d) (J : Instrument Z d)
    (alive : Bool) (ρ : JointOperator d r)
    (agree : ∀ y s, J.branch (b y) (estimate.branch (some s) ρ) =
      I.branch y (estimate.branch (some s) ρ))
    (y : Option Y) :
    (terminalProbe estimate J alive).branch (y.map b) ρ =
      (terminalProbe estimate I alive).branch y ρ := by
  cases y with
  | none =>
    simp only [Option.map_none, terminalProbe_none]
  | some y =>
    simp only [Option.map_some, terminalProbe_some, agree]

/-- A physical probe and common lookahead may use different Kraus
families. Matching the local branch maps and classical codecs suffices. -/
theorem probe_branch (estimate : Instrument (Option S) d) (P : Plan Ω E A d)
    (fine : Ω → Instrument (Option X) d) (W : ℕ) [NeZero W] (dummy : E) (alive : Bool)
    (e : Option Ω ≃ Fin roots) (b : (Ω × Option X) ≃ Fin outputs)
    (raw : Instrument (Fin roots × Option X) d) (block : Instrument (Fin outputs) d)
    (label : Fin roots × Option X → Option (Fin outputs)) (ρ : JointOperator d r)
    (rawBranch : ∀ (ω : Option Ω) (x : Option X),
      raw.branch (e ω,x) ρ = (RecorderCommonProbe.liveProbe estimate P fine W dummy alive).branch (ω,x) ρ)
    (commonBranch : ∀ (v : Ω × Option X) (s : S),
      block.branch (b v) (estimate.branch (some s) ρ) =
        (RecorderCommonProbe.common P fine W).branch v (estimate.branch (some s) ρ))
    (labelEncoding : ∀ (ω : Option Ω) (x : Option X),
      label (e ω,x) = (RecorderCommonProbe.label (ω,x)).map b)
    (y : Option (Fin outputs)) :
    (readout raw label).branch y ρ = (terminalProbe estimate block alive).branch y ρ := by
  let input := Equiv.prodCongr e (Equiv.refl (Option X))
  let output := Equiv.optionCongr b
  obtain ⟨old,rfl⟩ := output.surjective y
  calc
    _ = (readout (RecorderCommonProbe.liveProbe estimate P fine W dummy alive)
          RecorderCommonProbe.label).branch old ρ := by
      simp only [readout_branch]
      rw [← input.sum_comp]
      apply Finset.sum_congr rfl
      rintro ⟨ω,x⟩ _
      have index : input (ω,x) = (e ω,x) := rfl
      have codec : label (e ω,x) = output (RecorderCommonProbe.label (ω,x)) := labelEncoding ω x
      rw [index, codec, rawBranch ω x]
      by_cases h : RecorderCommonProbe.label (ω,x) = old
      · simp [h]
      · have h' : output (RecorderCommonProbe.label (ω,x)) ≠ output old :=
          fun eq => h (output.injective eq)
        simp [h,h']
    _ = (terminalProbe estimate (RecorderCommonProbe.common P fine W) alive).branch old ρ :=
      RecorderCommonProbe.readout_liveProbe_branch estimate P fine W dummy alive ρ old
    _ = _ :=
      (terminalProbe_encode b estimate (RecorderCommonProbe.common P fine W) block alive ρ commonBranch old).symm

end
end OwfCommit.RecorderReadoutEncoding
