import OwfCommit.Extraction.PivotCircuit.Init
import OwfCommit.Extraction.PivotCircuit.Run
import OwfCommit.Simulation.BranchWeights.LayoutLabel

/-! An exact native preparation of the registered two-send pivot. The
pointwise action on the blank subspace suffices for the row reflection. -/
namespace OwfCommit.PivotCircuitNative

open ClassicalInteraction NativeSenderOpening ProverInstruments Matrix SimulatorCost
open CHVWireOracle CHVPivotColumnsNative CHVPivotColumns
open CHVFullSpaceNode (Workspace binary layout gate initRegister)
open PivotCircuitAddress (spare spare_injective spare_zero)
open PivotCircuitCode (Path record record_injective on_path off_path)
open PivotCircuitPlan (Reg registered plan history history_injective accepted config)
open PivotCircuitWire (field width seat wires run_seat seat_place)
open PivotCircuitRun (body compiled finalState)
open CoherentSimulationShape (workspace bits traceWord)
open CoherentSimulationStage (ComputesPlan)
open CoherentSimulationReport (answer)
open RowOperatorSpec (blank data split)
open PivotCircuitTransport (load)
open FiniteGateSet (basis)
open VerifierInputWalk (Steps)
open UniformWordMachine (Machine)
open ProverResponseLaw (insert)
open scoped Classical
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400

variable {C : Circuit} {cap : ℕ} (R : Reg C cap) (live : Transcript → Bool)
  (offset pos w : ℕ) (q : Coordinate C) (p : ℕ) (header : Message) (M : Machine)

local notation "C₀" => CHVCoherentRow.rowProgram C live offset pos w q
local notation "time" => (offset + 2*pos)
local notation "row" => InteractiveHashing.encodeRow (n := w) pos
local notation "B" => config p cap w header
local notation "P₀" => plan R live offset pos w q
local notation "n₀" => workspace B M
local notation "s₀" => (cap+cap)
local notation "k₀" => width n₀ s₀
local notation "stored" => record C live offset pos w q

def trace (h : Bits w) (z : (C₀ h).Path) : Bits n₀ :=
  let g := history R live time q (row h) z
  let b := (P₀ h).accept g
  bits n₀ (traceWord B M b h 2 g (answer B b))

local notation "tr" => trace R live offset pos w q p header M

theorem trace_inj (h g : Bits w) (z : (C₀ h).Path) (y : (C₀ g).Path)
    (eq : tr h z = tr g y) : h = g ∧
      history R live time q (row h) z = history R live time q (row g) y :=
  SimulationBranchLayoutLabel.injective B M P₀ h g _ _ rfl rfl (congrArg (basis n₀) eq)

def address : Workspace C₀ → Bits k₀
  | none => fun _ => false
  | some ⟨h,z,k⟩ =>
    field (tr h z) (spare C live time q (row h) R.encode z k)

local notation "addr" => address R live offset pos w q p header M

def tag (n s : ℕ) : Fin (width n s) := Fin.castAdd (2+s) (Fin.natAdd n 0)
def flag (n s : ℕ) (nz : 0 < n) : Fin (width n s) := Fin.castAdd (2+s) (Fin.castAdd 1 ⟨0,nz⟩)

theorem marked (x : Workspace C₀) : addr x (tag n₀ s₀) = x.isSome := by
  rcases x with _ | ⟨h,z,k⟩
  · rfl
  · simp [address,field,PivotCircuitWire.pack,tag]

theorem bit (x : Workspace C₀) : addr x (flag n₀ s₀ (Nat.succ_pos _)) = binary C₀ x := by
  rcases x with _ | ⟨h,z,k⟩
  · rfl
  · rw [address,field,PivotCircuitWire.pack,flag,Fin.append_left,Fin.append_left]
    have t := accepted R live q offset pos w h
    let x := PivotCircuitRun.serial R live time q (row h) z
    exact t x

theorem address_injective : Function.Injective addr := by
  intro x y eq
  have m := congrFun eq (tag n₀ s₀)
  rw [marked,marked] at m
  rcases x with _ | ⟨h,z,k⟩ <;> rcases y with _ | ⟨g,y,l⟩ <;> try contradiction
  · rfl
  rw [address,address,field,field,PivotCircuitWire.pack,PivotCircuitWire.pack] at eq
  have a := split eq
  have f := trace_inj R live offset pos w q p header M h g z y (split a.1).1
  obtain ⟨e,t⟩ := f
  subst g
  have ey : z = y := history_injective R live time q (row h) t
  subst y
  have ek : k = l := spare_injective C live time q (row h) R.encode R.single z (split a.2).2
  subst l
  rfl

def code : Workspace C₀ ↪ Bits k₀ :=
  ⟨addr,address_injective R live offset pos w q p header M⟩

local notation "enc" => code R live offset pos w q p header M

def output (h : Bits w) (x : Path C live offset pos w q h) :=
  field (tr h x.1) (fun _ : Fin s₀ => false)

local notation "target" => output R live offset pos w q p header M
variable (dim : C.memory = 2^p)

theorem on_data (h : Bits w) (x : Path C live offset pos w q h) (i : Fin C.memory) :
    data (P := C₀) dim enc h (layout C₀ (i,stored h x)) =
      load dim (target h x) h i := by
  simp only [data,load,Function.Embedding.coeFn_mk,Equiv.symm_apply_apply,code,record,address,spare_zero]
  rfl

theorem columns (h : Bits w) :
    insert (data (P := C₀) dim enc h) * (gate C₀ h * initRegister C₀) =
      ∑ x : Path C live offset pos w q h,
        insert (load dim (target h x) h) * chronologicalOperator C live time q (row h) x := by
  ext i j : 1
  rw [Matrix.mul_apply,← (layout C₀).sum_comp,Fintype.sum_prod_type, Matrix.sum_apply]
  conv_rhs =>
    arg 2
    ext x
    rw [Matrix.mul_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have inj := record_injective C live offset pos w q h
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (stored h))), Finset.sum_image inj.injOn]
  · exact Finset.sum_congr rfl fun x _ => by rw [on_path]; simp only [ProverResponseLaw.insert,on_data]
  · intro s _ hs
    have absent (x) : s ≠ stored h x := fun eq => hs (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,eq.symm⟩)
    rw [off_path C live offset pos w q h s a j absent, mul_zero]

def program (cap p w : ℕ) (header : Message) (M : Machine) :
    Steps (p+width (workspace (config p cap w header) M) (cap+cap)+w) :=
  (show Steps (p+width (workspace (config p cap w header) M) (cap+cap)+w) from
    PivotCircuitInit.init (cap+cap) (config p cap w header) M) ++
    CircuitWiring.rename (wires p (workspace (config p cap w header) M) (cap+cap) w)
      (body p cap w header M)

variable (ok : ComputesPlan (config p cap w header) M (plan R live offset pos w q))

include ok in
theorem prepared (h : Bits w) :
    run (program cap p w header M) * insert (blank dim k₀ h) =
      insert (data (P := C₀) dim enc h) * (gate C₀ h * initRegister C₀) := by
  rw [program,run_append,Matrix.mul_assoc,
    PivotCircuitInit.prepared s₀ B M dim h,← Matrix.mul_assoc,
    run_seat p n₀ s₀ w h (body p cap w header M),
    Matrix.mul_assoc,compiled R live q offset pos w dim header M ok,
    columns,Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Matrix.mul_assoc]
  unfold finalState
  dsimp only [CoherentSimulationShape.atState]
  rw [seat_place s₀ w B M dim h]
  rfl

def setup (ok : ComputesPlan B M P₀) : RowOperatorSpec.Setup C₀ p k₀ where
  dim := dim
  code := enc
  nil := rfl
  reply := flag n₀ s₀ (Nat.succ_pos _)
  bit := bit R live offset pos w q p header M
  tag := tag n₀ s₀
  marked := marked R live offset pos w q p header M
  init := program cap p w header M
  prepared := prepared R live offset pos w q p header M dim ok

abbrev slots (u : SenderMachine.Program) (n w : ℕ) (header : Message) (M : Machine) :=
  width (workspace (config (SenderMachine.width u n) (u.gates.fuel n) w header) M)
    (u.gates.fuel n + u.gates.fuel n)

/-- The circuit contains the registered sender's two original measured
gate words. Its classical controller selects the next query and reply. -/
def native (P : BitProtocol) (u : SenderMachine.Program) (n : ℕ)
    (live : Transcript → Bool) (offset pos w : ℕ)
    (q : Coordinate (SenderMachine.interpreter.circuit P u n)) (header : Message) (M : Machine)
    (ok : ComputesPlan (config (SenderMachine.width u n) (u.gates.fuel n) w header)
      M (plan (registered P u n) live offset pos w q)) :
    RowOperatorSpec.Setup
      (CHVCoherentRow.rowProgram (SenderMachine.interpreter.circuit P u n) live offset pos w q)
      (SenderMachine.width u n) (slots u n w header M) :=
  setup (registered P u n) live offset pos w q (SenderMachine.width u n) header M rfl ok

end
end OwfCommit.PivotCircuitNative
