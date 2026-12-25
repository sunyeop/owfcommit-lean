import V19EmitProofGather
import V19EmitProofWave

/-! Complete addressed Record operation, with one fresh row field for
the correction. Rejecting the correction leaves the still-untouched
response registers initialized. -/
namespace OwfCommit.V19EmitProofHolding

open Matrix SimulatorCost V19DecodeProofWalk V19FiniteGateSet
open V19HeavyParentInstrument V19EmitProofField V19EmitProofFrames
open V19EmitProofLenses V19EmitProofCoin V19EmitProofPulse V19EmitProofPorts
open V19EmitProofCalls V19EmitProofPlaces V19EmitProofGather
open V19EmitProofProgram (Body Captures)
open V19EmitProofWalsh (Field)
open V19EmitProofEnabled (around)
open V19EmitProofRepeat (zero)
open V19EmitProofBudget (probes width)
open V19EmitProofSupport (check_columns)
open V19RowProofSpec (Setup)
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {w d p j : ℕ} {Q : Type} {P : Bits w → Program (Option (Bool × Q)) d}
  (S : Setup P p j) (c : Coin) (n k pad : ℕ)
local notation "D" => V19CHVFullSpaceNode.dim P
local notation "Y" => Bits (w+1)
local notation "W" => p+j+total w c.bits n k+2+pad

def pivot (p j w : ℕ) (c : Coin) (n k pad : ℕ) :=
  coordinates p j pad (target w c.bits n k)

def seed :=
  [stepOf (.x (pivot p j w c n k pad 0))] ++
    V19EmitProofWalsh.wires (Fin.tail (pivot p j w c n k pad)) ++
    around (body S pad (fourier w c.bits n k)) ((initial S c n k).word pad) ++
    V19EmitProofWalsh.wires (pivot p j w c n k pad)

def program : Body W n := ⟨seed S c n k pad,filter S c n k pad⟩

theorem target_field (i : Fin D) :
    Field (pivot p j w c n k pad) (fun y => bare S c n k pad y i) :=
  window S pad _ _ (V19EmitProofFrames.target_field _ _ _ _ _ _) _

theorem member (y : Y) (i : Fin D) :
    bare S c n k pad y i ∈ Set.range (capture S c n k pad y) := by
  refine ⟨(((i,zero w),zero n),blank k),?_⟩
  simp only [capture,V19EmitProofStable.all,hold,saved,blank,Equiv.apply_symm_apply]
  rfl

variable (room : Enough S c n k pad)

include room in
theorem prepare :
    Moves (seed S c n k pad) (place (bare S c n k pad (zero _)))
      (ports fun y => place (bare S c n k pad y))
      (V19EmitProofBank.bank (V19EmitProofFourier.fourier P)) := by
  refine V19EmitProofWave.complete P (bare S c n k pad) _ (target_field S c n k pad)
    (body S pad (fourier w c.bits n k)) ((initial S c n k).word pad)
    ?_ (V19EmitProofGrid.seed S c n k pad room)
  intro h
  have act := applies S pad (before c n k (Fin.cons true h)) (fourier w c.bits n k)
  have eq : before c n k (Fin.cons true h) ∘ fourier w c.bits n k = h := by
    rw [before,fourier_at,Fin.tail_cons]
  rw [eq] at act
  exact act

include room in
theorem left (y : Y) :
    let E := place (bare S c n k pad y)
    let U := run (filter S c n k pad).word
    V19EmitProofSupport.check (fresh S c n k pad) * (U * E) = U * E := by
  have law := (preserves S c n k pad room y).left (member S c n k pad y)
  have sub : Set.range (capture S c n k pad y) ⊆ fresh S c n k pad :=
    Set.subset_iUnion (fun b => Set.range (capture S c n k pad b)) y
  have eq := V19EmitProofSupport.intersection (fresh S c n k pad) (Set.range (capture S c n k pad y))
  rw [Set.inter_eq_self_of_subset_right sub] at eq
  dsimp only
  calc
    _ = V19EmitProofSupport.check (fresh S c n k pad) *
        (V19EmitProofSupport.check (Set.range (capture S c n k pad y)) *
          (run (filter S c n k pad).word * place (bare S c n k pad y))) := by rw [law]
    _ = _ := by rw [← Matrix.mul_assoc,eq,law]

include room in
theorem first :
    let E := place (bare S c n k pad (zero _))
    let U := run (program S c n k pad).word
    V19EmitProofSupport.check (fresh S c n k pad) * (U * E) = U * E := by
  have prep := prepare S c n k pad room
  unfold Moves at prep
  dsimp only [program,Body.word]
  rw [run_append,Matrix.mul_assoc _ (run (seed S c n k pad)),prep,concatenate,
    Matrix.mul_sum,Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [← Matrix.mul_assoc (run _),← Matrix.mul_assoc _ (run _ * _),left S c n k pad room y,
    Matrix.mul_assoc]

variable (r : ℕ)
local notation "N" => probes c r
local notation "K" => width c r

def proof (room : Enough S c N K pad) :
    Captures P c r (program S c N K pad) (place (bare S c N K pad (zero _)))
      (fun y => place (bare S c N K pad y)) where
  seed := prepare S c N K pad room
  filter y := {
    probe := fun v => place (hold S c N K pad y (blank K) v)
    view := fun z => place (bank S c N K pad y z)
    iso := place_gram (capture_inj S c N K pad y)
    start := start S c N K pad y
    tests := tests S c N K pad room y (blank K)
    share := share S c N K pad y
    phase := V19EmitProofGrid.tally S c N K pad room y
  }
  separate y _z ne := V19EmitProofSupport.disjoint (preserves S c N K pad room y)
    (member S c N K pad y) (apart S c N K pad ne)

end
end OwfCommit.V19EmitProofHolding
