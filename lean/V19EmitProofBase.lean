import V19EmitProofAnswerLaw
import V19EmitProofHolding
import V19EmitProofGuard
import V19EmitProofPost

/-! Boundary of the measured word. On a switch, the response is
allowed to start before measuring any part of the Record workspace. -/
namespace OwfCommit.V19EmitProofBase

open Matrix SimulatorCost V19DecodeProofWalk V19HeavyParentInstrument
open V19EmitProofLenses V19EmitProofFrames V19EmitProofCoin V19EmitProofPlaces
open V19EmitProofCalls V19EmitProofPulse V19EmitProofPorts V19EmitProofReform
open V19EmitProofPost V19EmitProofObserved
open V19EmitProofProjection (Label)
open V19EmitProofLabels (bit)
open V19EmitProofRepeat (zero)
open V19EmitProofDomain (valid)
open V19EmitProofSupport (check_columns check_adjoint check_range)
open V19EmitProofProgram (Separate)
open V19CoherentProofPad (zeros)
open V19CHVFullSpaceNode (Workspace)
open V19RowProofSpec (Setup)
open V19FlowProofLocal (block)
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {w d p j : ℕ} {Q : Type} {P : Bits w → Program (Option (Bool × Q)) d}
  (S : Setup P p j) (c : Coin) (n k pad : ℕ)

local notation "D" => V19CHVFullSpaceNode.dim P
local notation "Y" => Bits (w+1)
local notation "T" => total w c.bits n k
local notation "E" => env j T pad
local notation "W" => p+j+T+2+pad
local notation "V" => valid S T pad
local notation "A" => V19EmitProofAnswer.program S c n k pad
local notation "B" => V19EmitProofHolding.program S c n k pad
local notation "I₀" => bare S c n k pad (zero (w+1))

def source (w : ℕ) (c : Coin) (n k : ℕ) := before c n k (zero (w+1))

private theorem zero_add (a b : ℕ) : Fin.append (zero a) (zero b) = zero (a+b) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [V19EmitProofRepeat.zero]

theorem blank : mark S pad (source w c n k) none = zeros E := by
  have first : bit false = zero 1 := rfl
  simp only [mark,source,before,pack,response,record,first,S.nil]
  change Fin.append (Fin.append (Fin.append (zero j)
    (Fin.append (Fin.append (Fin.append (zero (w+c.bits)) (zero 1)) (zero n))
      (Fin.append (Fin.append (Fin.append (zero (w+1)) (zero w)) (zero n)) (zero (k+1)))))
      (zero 2)) (zero pad) = zero _
  simp only [zero_add]

private theorem member (i : Fin D) : I₀ i ∈ V :=
  ⟨source w c n k,i,rfl⟩

theorem valid_of_reach (l : Steps W)
    (ok : V19EmitProofSupport.check V * (run l * place I₀) = run l * place I₀)
    (x : Bits E)
    (nz : block (physical S.dim.symm (shape p j T pad) l) x ≠ 0) :
    ∃ u s, mark S pad (t := T) u s = x := by
  have eq : I₀ = tag P S.dim.symm (shape p j T pad) (mark S pad (source w c n k)) :=
    link S pad _
  rw [eq] at ok
  obtain ⟨i,u,a,e⟩ := reachable P S.dim.symm (shape p j T pad) l _ (blank S c n k pad) V ok x nz
  rw [link] at e
  exact ⟨u,_,point_injective S.dim.symm (shape p j T pad) e⟩

variable (room : Enough S c n k pad)
include room in
theorem kept (o : Option Y) :
    V19EmitProofSupport.check V * (run (A o).word * place I₀) =
      run (A o).word * place I₀ :=
  (V19EmitProofGuard.whole S c n k pad room o).left (member S c n k pad)

include room in
theorem joined :
    V19EmitProofSupport.check V * (run ((B).word ++ (A none).word) * place I₀) =
      run ((B).word ++ (A none).word) * place I₀ := by
  have sub : fresh S c n k pad ⊆ V := by
    intro x h
    obtain ⟨y,⟨⟨⟨a,b⟩,v⟩,z⟩,rfl⟩ := Set.mem_iUnion.mp h
    exact ⟨saved c n k y z v b,a,rfl⟩
  have eq := V19EmitProofSupport.intersection V (fresh S c n k pad)
  rw [Set.inter_eq_self_of_subset_right sub] at eq
  have prep := V19EmitProofHolding.first S c n k pad room
  dsimp only at prep
  have h : V19EmitProofSupport.check V * (run (B).word * place I₀) =
      run (B).word * place I₀ := by
    calc
      _ = V19EmitProofSupport.check V *
          (V19EmitProofSupport.check (fresh S c n k pad) * (run (B).word * place I₀)) := by rw [prep]
      _ = _ := by rw [← Matrix.mul_assoc,eq,prep]
  have law := V19EmitProofGuard.whole S c n k pad room none
  unfold V19EmitProofSupport.Keeps at law
  rw [run_append,Matrix.mul_assoc (run _),← Matrix.mul_assoc,law,Matrix.mul_assoc,h]

def separate (room : Enough S c n k pad) (y : Y) :
    Separate (p := W) (P := P) (c := c) (B).word (A none).word
      (place I₀) (place (bare S c n k pad y)) (fun l => place (offer S c n k pad y l)) where
  fresh := V19EmitProofSupport.check (fresh S c n k pad)
  done := V19EmitProofSupport.check (Set.range (answer S c n k pad y))
  first := V19EmitProofHolding.first S c n k pad room
  preserves := V19EmitProofAnswerLaw.whole S c n k pad room none y
  second l := by
    simpa only [Matrix.conjTranspose_mul,check_adjoint] using
      congrArg Matrix.conjTranspose (check_columns _ _ (done_mem S c n k pad y l))
  intersection := by
    rw [V19EmitProofSupport.intersection,cross,check_range (bare_inj S c n k pad y)]

end
end OwfCommit.V19EmitProofBase
