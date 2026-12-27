import OwfCommit.Binding.SecondPhase.SecondReadout
import OwfCommit.Extraction.NativeTrialCoupling

/-! The first opening in a second-branch transcript determines the string
returned after reflection. A digest outside the saved list certifies freshness. -/
namespace OwfCommit.UnlistedOpening

open SecondReadout NativeTrialCoupling TwoPhaseCommitment
open scoped Classical ENNReal
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {K : ProtocolGrid.KeyWire F}
  {f : FunctionFamily d} {R : PublicStop.Rule} {n : ℕ}
private abbrev A := ProtocolGrid.schedule K f
variable {i : Fin ((A (K := K) (f := f)).copies.count n)} {test : OpeningTest}
  (D : Row (ProtocolGrid.schedule K f) R n i test)

def key := K.read n (castWord (ProtocolGrid.keyWidth K f n) D.head.key)

def publicWord (positive : 1 ≤ n) : Option (Bits (F.width n)) :=
  (((ProtocolGrid.schedule K f).setup n).recordedFirst
    (Row.code (A := ProtocolGrid.schedule K f) (n := n) (i := i)) D.wire).map
    (fun p => castWord (ProtocolGrid.inputWidth K f n positive) p.1)

theorem checked_word (positive : 1 ≤ n) {b : Bool} {word : Message} (O : D.Checked b word) :
    publicWord D positive = some (castWord (ProtocolGrid.inputWidth K f n positive) O.σ) := by
  obtain ⟨first,read,_⟩ := O.first D
  simp [publicWord,read]

theorem public_hash (positive : 1 ≤ n) {x : Bits (F.width n)}
    (read : publicWord D positive = some x) : F.targetHashGame.hash n (key D) x = D.head.hash := by
  let A := ProtocolGrid.schedule K f
  let T := Row.code (A := A) (n := n) (i := i)
  cases h : (A.setup n).recordedFirst T D.wire with
  | none =>
    change ((A.setup n).recordedFirst T D.wire).map _ = some x at read
    simp [h] at read
  | some first =>
    rcases first with ⟨σ,tree⟩
    have eq : castWord (ProtocolGrid.inputWidth K f n positive) σ = x := by
      change ((A.setup n).recordedFirst T D.wire).map _ = some x at read
      simpa only [h,Option.map_some,Option.some.injEq] using read
    subst x
    obtain ⟨head,parsed,_,_,_,_,_,hash⟩ := (A.setup n).recordedFirst_fields T h
    have same := Option.some.inj (parsed.symm.trans D.header)
    subst head
    change (A.primitives n).targetHash _ _ = _ at hash
    rw [ProtocolGrid.targetWire, ← castWord_serialized (ProtocolGrid.keyWidth K f n) D.head.key,
      ← castWord_serialized (ProtocolGrid.inputWidth K f n positive) σ, K.target_native] at hash
    exact hash

/-- Every saved slot is tested with the actual parsed challenge key. -/
def unlistedDigest (saved : List (Bits (F.width n))) : Prop :=
  ∀ y ∈ saved, F.targetHashGame.hash n (key D) y ≠ D.head.hash

theorem positive_fresh (positive : 1 ≤ n) {saved : List (Bits (F.width n))}
    (unlisted : unlistedDigest D saved) (G : PhysicalReadout.Dilation test.dim)
    {b : Bool} {j : Fin (Row.space G)} (mass : 0 < D.coordinateMass G b j) :
    ∃ (x : Bits (F.width n)) (measured initial : Message) (O : D.Checked (!b) measured) (I : D.Checked b initial),
      publicWord D positive = some x ∧ x ∉ saved ∧ F.targetHashGame.hash n (key D) x = D.head.hash ∧
      (ProtocolGrid.schedule K f).copies.copyWitness n (test.witness (Row.system G j)) i = some measured ∧
      x = castWord (ProtocolGrid.inputWidth K f n positive) O.σ ∧ O.σ = I.σ := by
  obtain ⟨measured,initial,O,I,observed,same⟩ := D.positive_coordinate G mass
  have read := checked_word D positive O
  have hash := public_hash D positive read
  exact ⟨_,measured,initial,O,I,read,fun mem => unlisted _ mem hash,hash,observed,rfl,same⟩

end
end OwfCommit.UnlistedOpening
