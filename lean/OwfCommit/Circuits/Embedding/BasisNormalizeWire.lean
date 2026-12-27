import OwfCommit.Circuits.Embedding.BasisLaw
import OwfCommit.Circuits.Wiring.Commands

/-!
# A common output register by a static substitution of gate addresses

Reserve n + 1 initial data wires. When the old output layout fits, place
its flag and candidate wires at addresses 0 and 1 through n. Move every
other wire past this reserved interval, including the input and ancillas.
When the layout is invalid, move *all* wires, leaving the flag at zero.
The circuit itself needs no additional gates.
-/
namespace OwfCommit.CircuitBasis.Normalize

open Matrix SimulatorCost FiniteGateSet
open UniformInverter (Readout zeroBasis)
open VerifierInputWalk (Steps)
open CircuitWiring (rename)
open CoherentSimulationScatter (fill inside outside)
open CHVStartupWirePadding (pairBasis_apply)
open ProverResponseLaw (insert)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

def standard : Readout := ⟨0,1⟩

theorem standard_fits (n q : ℕ) : standard.Fits n (n+1+q) := by
  unfold Readout.Fits standard
  dsimp only
  omega

variable (R : Readout) (n q s : ℕ)

/-- The routing depends only on the old public layout and the sizes. -/
def address (i : ℕ) :=
  if R.Fits n q then
    if i = R.flag then 0
    else if R.first ≤ i ∧ i < R.first+n then 1 + (i-R.first)
    else n+1+i
  else n+1+i

theorem suffix {i : ℕ} (h : q ≤ i) : address R n q i = n+1+i := by
  by_cases fit : R.Fits n q
  · have flag := fit.1
    have width := fit.2.1
    rw [address,ite_eq_left fit,ite_eq_right (show i ≠ R.flag by omega),
      ite_eq_right (show ¬ (R.first ≤ i ∧ i < R.first+n) by omega)]
  · exact ite_eq_right fit

theorem flag (fit : R.Fits n q) : address R n q R.flag = 0 := by
  simp [address,fit]

theorem candidate (fit : R.Fits n q) (j : Fin n) :
    address R n q (R.first+j.val) = 1+j.val := by
  have sep := fit.2.2
  have h : R.first+j.val ≠ R.flag := by omega
  have valid : R.first ≤ R.first+j.val ∧ R.first+j.val < R.first+n := by omega
  rw [address,ite_eq_left fit,ite_eq_right h,ite_eq_left valid]
  omega

def route : Fin (q+s) ↪ Fin (n+1+q+s) where
  toFun i := ⟨address R n q i.val,by unfold address; split_ifs <;> omega⟩
  inj' i j h := by
    have e : address R n q i.val = address R n q j.val := congrArg Fin.val h
    apply Fin.ext
    unfold address at e
    split_ifs at e <;> omega

theorem route_suffix (i : Fin s) :
    route R n q s (Fin.natAdd q i) = Fin.natAdd (n+1+q) i := by
  apply Fin.ext
  change address R n q (q+i.val) = n+1+q+i.val
  rw [suffix R n q (Nat.le_add_right _ _)]
  omega

theorem untouched (bad : ¬ R.Fits n q) :
    (⟨0,by omega⟩ : Fin (n+1+q+s)) ∉ Set.range (route R n q s) := by
  rintro ⟨i,eq⟩
  have h : address R n q i.val = 0 := congrArg Fin.val eq
  rw [address,ite_eq_right bad] at h
  omega

def relabel : Fin (2^(q+s)) ↪ Fin (2^(n+1+q+s)) :=
  CircuitWiringInsert.insert (route R n q s)
    (fill (route R n q s) (fun _ => false)) (inside _ _)

theorem relabel_bit (j : Fin (2^(q+s))) (i : Fin (q+s)) :
    (basis _).symm (relabel R n q s j) (route R n q s i) = (basis _).symm j i :=
  congrFun (CircuitWiringInsert.restrict_insert (route R n q s)
    (fill (route R n q s) (fun _ => false)) (inside _ _) j) i

theorem relabel_zero (bad : ¬ R.Fits n q) (j : Fin (2^(q+s))) :
    (basis _).symm (relabel R n q s j) ⟨0,by omega⟩ = false := by
  simp only [relabel,CircuitWiringInsert.insert,Function.Embedding.coeFn_mk,
    Equiv.symm_apply_apply,fill,dite_eq_right (untouched R n q s bad)]

/-- In the initialized columns every data wire is blank, while every
wire after the data register has its old value. -/
theorem blank (x : Bits s) :
    fill (route R n q s) (fun _ => false) (Fin.append (fun _ : Fin q => false) x) =
      Fin.append (fun _ : Fin (n+1+q) => false) x := by
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro i
    rw [Fin.append_left]
    by_cases hit : Fin.castAdd s i ∈ Set.range (route R n q s)
    · obtain ⟨k,e⟩ := hit
      have lt : k.val < q := by
        by_contra! h
        have addr : address R n q k.val = i.val := congrArg Fin.val e
        rw [suffix R n q h] at addr
        omega
      rw [← e]
      have id := congrFun (inside (route R n q s) (fun _ => false)
        (Fin.append (fun _ : Fin q => false) x)) k
      rw [Function.comp_apply] at id
      rw [id]
      exact Fin.append_left (fun _ : Fin q => false) x (⟨k.val,lt⟩ : Fin q)
    · rw [fill,dite_eq_right hit]
  · intro i
    rw [Fin.append_right,← route_suffix R n q s i]
    exact (congrFun (inside (route R n q s) (fun _ => false)
      (Fin.append (fun _ : Fin q => false) x)) (Fin.natAdd q i)).trans
        (Fin.append_right (fun _ : Fin q => false) x i)

theorem start {m : ℕ} (a : ℕ) (x : Bits m) :
    relabel R n q (m+a) (input q a x (zeroBasis q)) =
      input (n+1+q) a x (zeroBasis (n+1+q)) := by
  simp only [input,Function.Embedding.coeFn_mk,pairBasis_apply,zeroBasis,
    Equiv.symm_apply_apply,relabel,CircuitWiringInsert.insert_basis,blank]

/-- The entire operator intertwines with the relabeling, so entangled
data and superpositions of the classical input are also allowed. -/
theorem action (w : Steps (q+s)) :
    run (rename (route R n q s) w) * insert (relabel R n q s) =
      insert (relabel R n q s) * run w :=
  CircuitWiringInsert.run_insert (route R n q s)
    (fill (route R n q s) (fun _ => false)) (inside _ _) (outside _ _) w

theorem gates (w : Steps (q+s)) : (rename (route R n q s) w).length = w.length :=
  List.length_map _

end
end OwfCommit.CircuitBasis.Normalize
