import OwfCommit.Opening.TerminalCircuit.Blocks

/-! A physical view consists of the opening labels on the retained
register, the read unitary and its final Boolean observation. -/
namespace OwfCommit.TerminalCircuitView

open ClassicalInteraction Matrix EdgeDephasing ProverResponseLaw
open CHVBranchTransport (embed)
open NPLocalResponse (select_intertwines)
open TerminalCircuitBlocks (Probe)
abbrev Word := List Bool
open scoped Classical
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 2000

open private OwfCommit.NativeResponseSectors.insert_gram from OwfCommit.Extraction.NativeResponseSectors

structure View (d : ℕ) where
  rotation : Operator d
  label : Fin d → Word
  accept : Fin d → Bool

namespace View

variable {d w q : ℕ} {ι : Type} {n : ι → ℕ}

def effect (V : View d) : Operator d :=
  V.rotationᴴ * selectionProjector V.accept * V.rotation

def probe (V : View d) (P : BitProtocol) (j : ℕ) (t : Transcript) : Probe d where
  effect := V.effect
  valid i := P.verify j t ((V.label i).headD false) ((V.label i).drop 1)
  bit i := (V.label i).headD false

def score (V : View d) (P : BitProtocol) (j : ℕ) (t : Transcript) :=
  (V.probe P j t).score

theorem none (V : View d) (disabled : ∀ i, V.accept i = false)
    (P : BitProtocol) (j : ℕ) (t : Transcript) (m : Bool) (σ : Operator d) :
    V.score P j t m σ = 0 := by
  have dead : selectionProjector V.accept = 0 := by
    simp [selectionProjector,disabled]
  simp [score,probe,Probe.score,NPLocalOpening.armScore,effect,dead]

structure Embeds (V : View d) (W : View w) (J K : Fin w ↪ Fin d) : Prop where
  rotate : V.rotation * insert J = insert K * W.rotation
  before : ∀ i, V.label (J i) = W.label i
  after : ∀ i, V.accept (K i) = W.accept i

variable {V : View d} {W : View w} {J K : Fin w ↪ Fin d}

theorem Embeds.effect (e : Embeds V W J K) :
    (insert J)ᴴ * V.effect * insert J = W.effect := by
  have h := select_intertwines K V.accept W.accept e.after
  simp only [View.effect,Matrix.mul_assoc]
  rw [e.rotate,← Matrix.mul_assoc (selectionProjector V.accept),h,
    ← Matrix.mul_assoc (insert J)ᴴ,← Matrix.conjTranspose_mul,e.rotate,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (insert K)ᴴ,OwfCommit.NativeResponseSectors.insert_gram,Matrix.one_mul]

theorem Embeds.disjoint {B : View q} {L R : Fin q ↪ Fin d}
    (e : Embeds V W J K) (g : Embeds V B L R)
    (sep : ∀ i j, K i ≠ R j) :
    (insert J)ᴴ * V.effect * insert L = 0 := by
  have h := select_intertwines R V.accept B.accept g.after
  simp only [View.effect,Matrix.mul_assoc]
  rw [g.rotate,← Matrix.mul_assoc (selectionProjector V.accept),h,
    ← Matrix.mul_assoc (insert J)ᴴ,← Matrix.conjTranspose_mul,e.rotate,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (insert K)ᴴ,ResponseReflection.disjoint K R sep,
    Matrix.zero_mul,Matrix.mul_zero]

theorem Embeds.score (e : Embeds V W J K) (P : BitProtocol) (j : ℕ) (t : Transcript)
    (m : Bool) (σ : Operator w) :
    V.score P j t m (embed (insert J) σ) = W.score P j t m σ :=
  Probe.restrict (V.probe P j t) (W.probe P j t) J e.effect
    (fun i => by simp only [probe,e.before]) (fun i => by simp only [probe,e.before]) m σ

theorem sum [Fintype ι] (V : View d) (W : ∀ i, View (n i))
    (J K : ∀ i, Fin (n i) ↪ Fin d)
    (e : ∀ i, Embeds V (W i) (J i) (K i))
    (sep : ∀ i j, i ≠ j → ∀ a b, K i a ≠ K j b)
    (A : ∀ i, Matrix (Fin (n i)) (Fin q) ℂ) (σ : Operator q)
    (P : BitProtocol) (j : ℕ) (t : Transcript) (m : Bool) :
    V.score P j t m (embed (∑ i, insert (J i) * A i) σ) =
      ∑ i, (W i).score P j t m (embed (A i) σ) :=
  Probe.blocks (V.probe P j t) (fun i => (W i).probe P j t) J
    (fun i l h => (e i).disjoint (e l) (sep i l h)) (fun i => (e i).effect)
    (fun i a => by simp only [probe,(e i).before]) (fun i a => by simp only [probe,(e i).before])
    A σ m

end View
end
end OwfCommit.TerminalCircuitView
