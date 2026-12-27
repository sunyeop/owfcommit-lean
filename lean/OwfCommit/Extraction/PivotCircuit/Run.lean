import OwfCommit.Extraction.PivotCircuit.Plan

/-! The controller executes both scheduled sends and leaves the two
environment slots as a coherent record of their true Kraus indices. -/
namespace OwfCommit.PivotCircuitRun

open ClassicalInteraction NativeSenderOpening ProverInstruments Matrix SimulatorCost
open CHVWireOracle CHVPivotColumnsNative CHVPivotColumns
open PivotCircuitAddress PivotCircuitCode PivotCircuitPlan
open CoherentSimulationStage (ComputesPlan state)
open CoherentSimulationShape (atState physical)
open CoherentSimulationLayout (stage conclude)
open CoherentSimulationReport (answer verdict)
open VerifierInputWalk (Steps)
open UniformWordMachine (Machine)
open ProverResponseLaw (insert)
open scoped Classical
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1800

variable {C : Circuit} {cap : ℕ} (R : Reg C cap) (live : Transcript → Bool)
  (j : ℕ) (q : Coordinate C) (row : Message)

include R in
theorem next_rank (r : Option (Message × Coordinate C)) (b : (next C live j r).Path) :
    (next C live j r).instrument.rank b = 1 := by
  rcases r with _ | ⟨_,mid⟩
  · rfl
  · exact R.ranks (j+1) mid.1 mid.2 b

def index0 {s : ℕ} (h : s = 1) : Fin s := ⟨0,h.symm ▸ Nat.zero_lt_one⟩

def serial : Reports C live j q row ≃ Chronological C live j q row where
  toFun z :=
    ⟨z,index0 (R.ranks j q.1 q.2 z.1),index0 (next_rank R live j _ z.2)⟩
  invFun x := x.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨a,b⟩,i,k⟩
    have ei : i = index0 (R.ranks j q.1 q.2 a) := by
      apply Fin.ext
      have u : i.val < (C.send j q.1 q.2).instrument.rank a := i.isLt
      rw [R.ranks] at u
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ u)
    have ek : k = index0 (next_rank R live j ((prompt C live j q row).report a) b) := by
      apply Fin.ext
      have u : k.val < (ack C live j q row a).instrument.rank b := k.isLt
      change k.val < (next C live j ((prompt C live j q row).report a)).instrument.rank b at u
      have v := u.trans_le (next_rank R live j _ b).le
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ v)
    subst i
    subst k
    rfl

variable (offset pos w : ℕ) {p : ℕ} (dim : C.memory = 2^p) (header : Message) (M : Machine)

local notation "B" => config p cap w header
local notation "P₀" => plan R live offset pos w q
local notation "time" => (offset + 2*pos)
local notation "row₀" => InteractiveHashing.encodeRow (n := w) pos
local notation "history₀" => history R live time q
local notation "phase₀" => stage B M (⟨0,by exact Nat.zero_lt_succ _⟩)
local notation "phase₁" => stage B M (⟨1,by exact Nat.lt_succ_self 1⟩)

variable (ok : ComputesPlan (config p cap w header) M (plan R live offset pos w q))
include ok in
theorem initial (h : Bits w) :
    run phase₀ * insert (state B M dim.symm h []) =
      ∑ a : Fin (C.send time q.1 q.2).outcomes,
        insert (state B M dim.symm h [R.encode time q.1 q.2 a]) *
          (C.send time q.1 q.2).instrument.kraus a (index0 (R.ranks time q.1 q.2 a)) := by
  have e := CoherentSimulationStage.one B M dim.symm P₀ h [] (Nat.zero_lt_succ _) ok
    (bounded R live q offset pos w p header)
  have eq : (P₀ h).word [] = some (R.word time q.1 q.2) := rfl
  rw [eq] at e
  refine e.trans ?_
  dsimp only
  rw [← (R.address time q.1 q.2).sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  rw [R.entry]
  rfl

include ok in
theorem second (h : Bits w) (v : Bits cap) (r : Option (Message × Coordinate C))
    (eq : (P₀ h).word [v] = nextWord R time r) :
    run phase₁ * insert (state B M dim.symm h [v]) =
      ∑ b : (next C live time r).Path,
        insert (state B M dim.symm h [v,lastBits C live time R.encode r b]) *
          nextOperator C live time r b (index0 (next_rank R live time r b)) := by
  have e := CoherentSimulationStage.one B M dim.symm P₀ h [v] (Nat.lt_succ_self 1) ok
    (bounded R live q offset pos w p header)
  rw [eq] at e
  rcases r with _ | ⟨_,mid⟩
  · rw [nextWord] at e
    let _ : Unique (next C live time none).Path := inferInstanceAs (Unique Unit)
    rw [Fintype.sum_unique,nextOperator,Matrix.mul_one]
    exact e
  · rw [nextWord] at e
    refine e.trans ?_
    dsimp only
    rw [← (R.address (time+1) mid.1 mid.2).sum_comp]
    apply Finset.sum_congr rfl
    intro b _
    rw [nextOperator,R.entry]
    rfl


def body (p cap w : ℕ) (header : Message) (M : Machine) : Steps (physical (config p cap w header) M) :=
  stage (config p cap w header) M ⟨0,Nat.zero_lt_succ _⟩ ++
    stage (config p cap w header) M ⟨1,Nat.lt_succ_self 1⟩ ++ conclude (config p cap w header) M

def finalState (h : Bits w) (g : List (Bits cap)) :=
  let b := (P₀ h).accept g
  atState B M dim.symm b h 2 g (answer B b)

include ok in
theorem done (h : Bits w) (u v : Bits cap) :
    run (conclude B M) * insert (state B M dim.symm h [u,v]) =
      insert (finalState R live q offset pos w dim header M h [u,v]) := by
  exact verdict B M dim.symm h (hist := [u,v]) rfl _ (ok.done h [u,v] rfl)

include ok in
theorem compiled (h : Bits w) :
    run (body p cap w header M) * insert (state B M dim.symm h []) =
      ∑ x : Path C live offset pos w q h,
        insert (finalState R live q offset pos w dim header M h (history₀ (row₀ h) x.1)) *
          chronologicalOperator C live time q (row₀ h) x := by
  rw [body,run_append,run_append,Matrix.mul_assoc,Matrix.mul_assoc,
    initial R live q offset pos w dim header M ok h,Matrix.mul_sum,Matrix.mul_sum,
    ← (serial R live time q (row₀ h)).sum_comp]
  have distribute {A : Type} [AddCommMonoid A]
      (f : Reports C live time q (row₀ h) → A) :
      ∑ z, f z = ∑ a : Fin (C.send time q.1 q.2).outcomes,
        ∑ b : (ack C live time q (row₀ h) a).Path, f ⟨a,b⟩ :=
    Fintype.sum_sigma (α := fun a : Fin (C.send time q.1 q.2).outcomes =>
      (ack C live time q (row₀ h) a).Path) f
  rw [distribute]
  apply Finset.sum_congr rfl
  intro a _
  have nextEq : (P₀ h).word [R.encode time q.1 q.2 a] =
      nextWord R time ((prompt C live time q (row₀ h)).report a) := by
    change nextWord R time ((prompt C live time q (row₀ h)).report
      (R.decode time q.1 q.2 (R.encode time q.1 q.2 a))) = _
    rw [Reg.read]
  rw [← Matrix.mul_assoc (run phase₁), second R live q offset pos w dim header M ok h _ _ nextEq,
    Matrix.sum_mul, Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,done R live q offset pos w dim header M ok,
    Matrix.mul_assoc]
  rfl

end
end OwfCommit.PivotCircuitRun
