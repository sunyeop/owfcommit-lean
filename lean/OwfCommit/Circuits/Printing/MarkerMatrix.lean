import OwfCommit.Circuits.Ancillas.NativeMatrix
import OwfCommit.Circuits.Wiring.Basic
import OwfCommit.Simulation.Coherent.Pad

/-!
# Prefixing a fresh measurement with one bit

Leave the private wires in place, move each old work address one place
to the right and flip the intervening wire once. The renamed circuit
does not touch that wire. This preserves every complex matrix entry on
the marked outcomes and gives zero on the other outcomes.
-/
namespace OwfCommit.PrintedCircuit.Static.Marker

open Matrix
open SimulatorCost (run)
open FiniteGateSet (basis stepOf x_entry)
open FreshAncilla (Simple)
open CHVStartupWirePadding (pairBasis_apply)
open CoherentSimulationPad (zeros unzero)
open CircuitWiring (rename run_rename)
open VerifierInputWalk (Steps)
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 530000
set_option maxRecDepth 2400

def flag (q w : ℕ) : Fin (q+(w+1)) := Fin.natAdd q 0

def route (q w : ℕ) : Fin (q+w) ↪ Fin (q+(w+1)) where
  toFun i := ⟨if i.val < q then i.val else i.val + 1,by split <;> omega⟩
  inj' i j eq := by
    have e : (if i.val < q then i.val else i.val + 1) =
        (if j.val < q then j.val else j.val + 1) := congrArg Fin.val eq
    apply Fin.ext
    split_ifs at e <;> omega

/-- The reader is left empty so that the outer construction can attach
its own report to the marked suffix. -/
def tagged {q : ℕ} (S : Simple q) : Simple q where
  work := S.work + 1
  gates := stepOf (.x (flag q S.work)) :: rename (route q S.work) S.gates
  answer _ := []

variable {q w : ℕ}

private theorem front (i : Fin q) :
    route q w (Fin.castAdd w i) = Fin.castAdd (w+1) i := by
  apply Fin.ext
  exact ite_eq_left i.isLt

private theorem back (i : Fin w) :
    route q w (Fin.natAdd q i) = Fin.natAdd q i.succ := by
  apply Fin.ext
  change (if q+i.val < q then q+i.val else q+i.val+1) = q+(i.val+1)
  rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),Nat.add_assoc]

private theorem unused : flag q w ∉ Set.range (route q w) := by
  rintro ⟨i,e⟩
  have h : (if i.val < q then i.val else i.val+1) = q+0 := congrArg Fin.val e
  split at h <;> omega

private theorem only_flag (i : Fin (q+(w+1))) (h : i ∉ Set.range (route q w)) :
    i = flag q w := by
  revert h
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact fun no => (no ⟨Fin.castAdd w j,front j⟩).elim
  · refine Fin.cases (fun _ => rfl) (fun j no => ?_) j
    exact (no ⟨Fin.natAdd q j,back j⟩).elim

private theorem sides (a : Bits q) (c : Bool) (u : Bits w) :
    Fin.append a (Fin.cons c u) ∘ route q w = Fin.append a u := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Function.comp_apply,front,Fin.append_left]
  · simp only [Function.comp_apply,back,Fin.append_right,Fin.cons_succ]

private theorem spectator (a b : Bits q) (c : Bool) (u v : Bits w) :
    (∀ i, i ∉ Set.range (route q w) →
      Fin.append a (Fin.cons c u) i = Fin.append b (Fin.cons true v) i) ↔ c = true := by
  constructor
  · intro h
    simpa only [flag,Fin.append_right,Fin.cons_zero] using h _ unused
  · rintro rfl i hi
    simp only [only_flag i hi,flag,Fin.append_right,Fin.cons_zero]

private theorem write_flag (b : Bits q) (w : ℕ) :
    Function.update (Fin.append b (zeros (w+1))) (flag q w)
        (!(Fin.append b (zeros (w+1)) (flag q w))) =
      Fin.append b (Fin.cons true (zeros w)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have ne : Fin.castAdd (w+1) j ≠ flag q w := fun h =>
      unused ⟨Fin.castAdd w j,(front j).trans h⟩
    rw [Function.update_of_ne ne,Fin.append_left,Fin.append_left]
  · refine Fin.cases ?_ (fun j => ?_) j
    · rw [flag,Function.update_self,Fin.append_right,Fin.append_right,Fin.cons_zero]
      rfl
    · have ne : Fin.natAdd q j.succ ≠ flag q w := fun h =>
        unused ⟨Fin.natAdd q j,(back j).trans h⟩
      rw [Function.update_of_ne ne,Fin.append_right,Fin.append_right,Fin.cons_succ]
      rfl

private theorem toggle (W : Steps q) (i : Fin q) (a b : Bits q) :
    run (stepOf (.x i) :: W) (basis q a) (basis q b) =
      run W (basis q a) (basis q (Function.update b i (!b i))) := by
  rw [run,Matrix.mul_apply,← (basis q).sum_comp]
  simp [x_entry,mul_ite]

variable (S : Simple q)

/-- The leading measurement is deterministic. Both expressions refer
to the same private input and output basis coordinates. -/
theorem prefixed (a : Bool) (i : Fin (2^S.work)) :
    (tagged S).column (basis (S.work+1) (Fin.cons a ((basis S.work).symm i))) =
      if a then S.column i else 0 := by
  ext j k : 1
  simp only [Simple.column,Matrix.submatrix_apply,tagged,pairBasis_apply,
    Equiv.symm_apply_apply,unzero,toggle,write_flag,run_rename,spectator,sides]
  cases a <;> rfl

/-- The injection between the original and marked sets of outcomes. -/
def index : Fin (2^S.work) ↪ Fin (2^(tagged S).work) where
  toFun i := basis (S.work+1) (Fin.cons true ((basis S.work).symm i))
  inj' i j e := by
    have h := (basis (S.work+1)).injective e
    apply (basis S.work).symm.injective
    funext k
    simpa only [Fin.cons_succ] using congrFun h k.succ

theorem column (i : Fin (2^S.work)) :
    (tagged S).column (basis (S.work+1) (Fin.cons true ((basis S.work).symm i))) =
      S.column i := prefixed S true i

theorem column_index (i : Fin (2^S.work)) :
    (tagged S).column (index S i) = S.column i := column S i

theorem outside (j : Fin (2^(S.work+1))) (h : (basis (S.work+1)).symm j 0 = false) :
    (tagged S).column j = 0 := by
  have e : Fin.cons false (Fin.tail ((basis (S.work+1)).symm j)) =
      (basis (S.work+1)).symm j := by rw [← h,Fin.cons_self_tail]
  simpa only [Equiv.symm_apply_apply,e,Equiv.apply_symm_apply,Bool.false_eq_true,ite_false] using
    prefixed S false (basis S.work (Fin.tail ((basis (S.work+1)).symm j)))

theorem outside_range (j : Fin (2^(tagged S).work)) (h : j ∉ Set.range (index S)) :
    (tagged S).column j = 0 := by
  apply outside
  cases e : (basis (S.work+1)).symm j 0 with
  | false => rfl
  | true =>
    exfalso
    apply h
    refine ⟨basis S.work (Fin.tail ((basis (S.work+1)).symm j)),?_⟩
    simp only [index,Function.Embedding.coeFn_mk,Equiv.symm_apply_apply,
      ← e,Fin.cons_self_tail,Equiv.apply_symm_apply]

end
end OwfCommit.PrintedCircuit.Static.Marker
