import OwfCommit.Extraction.CHV.WireOracle

/-! The canonical continuation instrument has extra zero Kraus entries.
Its nonzero candidates are exactly the chronological pairs of fine outcomes. -/
namespace OwfCommit.CHVPivotColumns

open ClassicalInteraction Matrix NativeSenderOpening ProverInstruments RewindCircuit
open HeavyParentInstrument InstrumentComposition RecorderMarginals
open scoped Classical ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.InstrumentComposition.paths OwfCommit.InstrumentComposition.pathIndex
  OwfCommit.InstrumentComposition.amplitude from OwfCommit.Quantum.InstrumentComposition

section Continue

variable {A : Type} [Fintype A] {d : ℕ} {B : A → Type} [∀ a, Fintype (B a)]
  (I : Instrument A d) (J : ∀ a, Instrument (B a) d)

private abbrev read (a : A) := readout (J a) (Sigma.mk a)
private abbrev pureRead (a : A) (b : B a) := sample (PMF.pure (⟨a,b⟩ : Sigma B)) d
private abbrev account := keepDependent I J

/-- The two hidden Kraus indices for an actual chronological branch. -/
abbrev Fine (z : Sigma B) := Fin (I.rank z.1) × Fin ((J z.1).rank z.2)

abbrev ActualFine := Σ a : A, (Fin (I.rank a) × Σ b : B a, Fin ((J a).rank b))

private def trim (a : A) (z : Sigma B) :
    OwfCommit.InstrumentComposition.paths (J a) (pureRead a) z ≃ (Σ b : B a, Fin ((J a).rank b)) where
  toFun x := ⟨x.1,x.2.1⟩
  invFun x := ⟨x.1,x.2,(0 : Fin 1)⟩
  left_inv := by
    rintro ⟨b,j,k⟩
    change Fin 1 at k
    have only : k = (0 : Fin 1) := Subsingleton.elim _ _
    subst k
    rfl
  right_inv := by rintro ⟨b,j⟩; rfl

/-- The implementation-independent Kraus numbering, including zero entries,
is a bijection to the actual fine outcomes before the readout comparison. -/
def actualIndex (z : Sigma B) : Fin ((account I J).rank z) ≃ ActualFine I J :=
  (OwfCommit.InstrumentComposition.pathIndex I (read J) z).symm.trans
    (Equiv.sigmaCongrRight fun a => Equiv.prodCongr (Equiv.refl _) <|
      (OwfCommit.InstrumentComposition.pathIndex (J a) (pureRead a) z).symm.trans (trim J a z))

def encodeFine (z : Sigma B) (p : Fine I J z) : Fin ((account I J).rank z) :=
  (actualIndex I J z).symm ⟨z.1,p.1,z.2,p.2⟩

private def pairOf (x : ActualFine I J) :
    Sigma B := ⟨x.1,x.2.2.1⟩

private def agree (z : Sigma B) (x : ActualFine I J) : Option (Fine I J z) :=
  if eq : pairOf I J x = z then
    some (eq ▸ ((x.2.1,x.2.2.2) : Fine I J (pairOf I J x)))
  else none

def decodeFine (z : Sigma B) (k : Fin ((account I J).rank z)) : Option (Fine I J z) :=
  agree I J z (actualIndex I J z k)

private theorem actual_encode (z : Sigma B) (p : Fine I J z) :
    actualIndex I J z (encodeFine I J z p) = ⟨z.1,p.1,z.2,p.2⟩ :=
  (actualIndex I J z).apply_symm_apply _

@[simp] theorem decode_encodeFine (z : Sigma B) (p : Fine I J z) :
    decodeFine I J z (encodeFine I J z p) = some p := by
  unfold decodeFine
  rw [actual_encode]
  have h : pairOf I J (⟨z.1,p.1,z.2,p.2⟩ : ActualFine I J) = z := by cases z; rfl
  rw [agree,dite_eq_left h]
  cases z
  rfl

private theorem reconstruct (x : ActualFine I J) (z : Sigma B) (h : pairOf I J x = z) :
    let p := (h ▸ ((x.2.1,x.2.2.2) : Fine I J (pairOf I J x)))
    (⟨z.1,p.1,z.2,p.2⟩ : ActualFine I J) = x := by
  rcases x with ⟨a,i,b,j⟩
  subst z
  rfl

theorem encode_of_decodeFine (z : Sigma B) (k : Fin ((account I J).rank z)) (p : Fine I J z)
    (h : decodeFine I J z k = some p) : encodeFine I J z p = k := by
  unfold decodeFine agree at h
  by_cases equal : pairOf I J (actualIndex I J z k) = z
  · rw [dite_eq_left equal] at h
    injection h with hp
    subst p
    apply (actualIndex I J z).injective
    rw [actual_encode]
    exact reconstruct I J _ z equal
  · rw [dite_eq_right equal] at h
    cases h

theorem encodeFine_injective (z : Sigma B) : Function.Injective (encodeFine I J z) := by
  intro a b equal
  simpa using congrArg (decodeFine I J z) equal

private theorem pureRead_kraus (a : A) (b : B a) (z : Sigma B) (i : Fin 1) :
    (pureRead (d := d) a b).kraus z i = if (⟨a,b⟩ : Sigma B) = z then 1 else 0 := by
  by_cases eq : (⟨a,b⟩ : Sigma B) = z
  · simp [pureRead,sample,OwfCommit.InstrumentComposition.amplitude,PMF.pure_apply,eq]
  · simp [pureRead,sample,OwfCommit.InstrumentComposition.amplitude,PMF.pure_apply,eq,Ne.symm eq]

private theorem product_cast {z z' : Sigma B} (h : z = z') (p : Fine I J z) :
    (J z'.1).kraus z'.2 (h ▸ p : Fine I J z').2 * I.kraus z'.1 (h ▸ p : Fine I J z').1 =
      (J z.1).kraus z.2 p.2 * I.kraus z.1 p.1 := by
  subst z'
  rfl

/-- The initialized Kraus matrix is a product of the two selected operators.
Every inconsistent index is exactly zero, including indices that report the
same public messages while naming different fine outcomes. -/
theorem keepDependent_kraus (z : Sigma B) (k : Fin ((account I J).rank z)) :
    (account I J).kraus z k =
      match decodeFine I J z k with
      | none => 0
      | some (i,j) => (J z.1).kraus z.2 j * I.kraus z.1 i := by
  let first := (OwfCommit.InstrumentComposition.pathIndex I (read J) z).symm k
  let second := (OwfCommit.InstrumentComposition.pathIndex (J first.1) (pureRead first.1) z).symm first.2.2
  have eq :
      (account I J).kraus z k =
        ((pureRead first.1 second.1).kraus z second.2.2 * (J first.1).kraus second.1 second.2.1) *
          I.kraus first.1 first.2.1 := rfl
  rw [eq,pureRead_kraus]
  by_cases same : (⟨first.1,second.1⟩ : Sigma B) = z
  · rw [ite_eq_left same,Matrix.one_mul]
    change _ = (match if h : (⟨first.1,second.1⟩ : Sigma B) = z then
      some (h ▸ ((first.2.1,second.2.1) : Fine I J ⟨first.1,second.1⟩)) else none with
      | none => 0
      | some (i,j) => (J z.1).kraus z.2 j * I.kraus z.1 i)
    rw [dite_eq_left same]
    exact (product_cast I J same (first.2.1,second.2.1)).symm
  · rw [ite_eq_right same,Matrix.zero_mul,Matrix.zero_mul]
    change _ = (match if h : (⟨first.1,second.1⟩ : Sigma B) = z then
      some (h ▸ ((first.2.1,second.2.1) : Fine I J ⟨first.1,second.1⟩)) else none with
      | none => 0
      | some (i,j) => (J z.1).kraus z.2 j * I.kraus z.1 i)
    rw [dite_eq_right same]

theorem encoded_kraus (z : Sigma B) (p : Fine I J z) :
    (account I J).kraus z (encodeFine I J z p) = (J z.1).kraus z.2 p.2 * I.kraus z.1 p.1 := by
  rw [keepDependent_kraus,decode_encodeFine]

end Continue
end
end OwfCommit.CHVPivotColumns
