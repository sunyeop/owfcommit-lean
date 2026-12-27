import OwfCommit.Circuits.Embedding.BasisLaw
import OwfCommit.Circuits.Wiring.Commands

/-!
# A fresh always-success bit

Shift all old wires, including all inputs, by one. The first qubit is
initialized to zero and flipped by a single X. The following operator
identity acts on every input column, before selecting a readout.
-/
namespace OwfCommit.CircuitBasis.Total

open Matrix SimulatorCost FiniteGateSet
open UniformInverter (zeroBasis)
open VerifierInputWalk (Steps)
open CircuitWiring (rename)
open CHVStartupWirePadding (pairBasis_apply)
open ProverResponseLaw (insert)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable (q s : ℕ)

def first : Fin (1+q+s) := ⟨0,by omega⟩

def shift : Fin (q+s) ↪ Fin (1+q+s) where
  toFun i := ⟨1+i.val,by omega⟩
  inj' i j h := Fin.ext (Nat.add_left_cancel (show 1+i.val = 1+j.val from congrArg Fin.val h))

theorem shift_ne (i : Fin (q+s)) : shift q s i ≠ first q s := by
  intro h
  have e : 1 + i.val = 0 := congrArg Fin.val h
  omega

theorem cases_wire (j : Fin (1+q+s)) : j = first q s ∨ j ∈ Set.range (shift q s) := by
  by_cases h : j.val = 0
  · exact Or.inl (Fin.ext h)
  · right
    refine ⟨⟨j.val-1,by omega⟩,Fin.ext ?_⟩
    change 1+(j.val-1) = j.val
    omega

def prepend (b : Bool) (v : Bits (q+s)) (j : Fin (1+q+s)) : Bool :=
  if h : j.val = 0 then b else v ⟨j.val-1,by omega⟩

theorem head (b : Bool) (v : Bits (q+s)) : prepend q s b v (first q s) = b := rfl

theorem inside (b : Bool) (v : Bits (q+s)) : prepend q s b v ∘ shift q s = v := by
  funext i
  simp only [Function.comp_apply,prepend,shift,Function.Embedding.coeFn_mk,
    dite_eq_right (show ¬ (1+i.val = 0) by omega)]
  congr 1
  exact Fin.ext (by dsimp; omega)

theorem outside (b : Bool) (v w : Bits (q+s)) (j : Fin (1+q+s))
    (h : j ∉ Set.range (shift q s)) : prepend q s b v j = prepend q s b w j := by
  rw [(cases_wire q s j).resolve_right h,head,head]

theorem flip (v : Bits (q+s)) :
    Function.update (prepend q s false v) (first q s) true = prepend q s true v := by
  funext j
  rcases cases_wire q s j with rfl|⟨i,rfl⟩
  · rw [Function.update_self,head]
  · rw [Function.update_of_ne (shift_ne q s i)]
    exact (congrFun (inside q s false v) i).trans (congrFun (inside q s true v) i).symm

def relabel (b : Bool) : Fin (2^(q+s)) ↪ Fin (2^(1+q+s)) :=
  CircuitWiringInsert.insert (shift q s) (prepend q s b) (inside q s b)

theorem relabel_basis (b : Bool) (v : Bits (q+s)) :
    relabel q s b (basis _ v) = basis _ (prepend q s b v) :=
  CircuitWiringInsert.insert_basis _ _ _ v

theorem relabel_head (b : Bool) (j : Fin (2^(q+s))) :
    (basis _).symm (relabel q s b j) (first q s) = b := by
  obtain ⟨v,rfl⟩ := (basis _).surjective j
  rw [relabel_basis,Equiv.symm_apply_apply,head]

theorem relabel_bit (b : Bool) (j : Fin (2^(q+s))) (k : Fin (q+s)) :
    (basis _).symm (relabel q s b j) (shift q s k) = (basis _).symm j k :=
  congrFun (CircuitWiringInsert.restrict_insert (shift q s) (prepend q s b) (inside q s b) j) k

theorem blank (z : Bits s) :
    prepend q s false (Fin.append (fun _ : Fin q => false) z) =
      Fin.append (fun _ : Fin (1+q) => false) z := by
  funext j
  rcases cases_wire q s j with rfl|⟨i,rfl⟩
  · rw [head]
    exact (Fin.append_left (fun _ : Fin (1+q) => false) z ⟨0,by omega⟩).symm
  · have old := congrFun (inside q s false (Fin.append (fun _ : Fin q => false) z)) i
    refine old.trans ?_
    refine Fin.addCases ?_ ?_ i
    · intro k
      have h : shift q s (Fin.castAdd s k) = Fin.castAdd s (⟨1+k.val,by omega⟩ : Fin (1+q)) := rfl
      rw [h,Fin.append_left,Fin.append_left]
    · intro k
      have h : shift q s (Fin.natAdd q k) = Fin.natAdd (1+q) k := by
        apply Fin.ext
        change 1+(q+k.val) = 1+q+k.val
        omega
      rw [h,Fin.append_right,Fin.append_right]

theorem start {m : ℕ} (a : ℕ) (x : Bits m) :
    relabel q (m+a) false (input q a x (zeroBasis q)) =
      input (1+q) a x (zeroBasis (1+q)) := by
  simp only [input,Function.Embedding.coeFn_mk,pairBasis_apply,zeroBasis,
    Equiv.symm_apply_apply,relabel_basis,blank]

def word (w : Steps (q+s)) : Steps (1+q+s) :=
  stepOf (.x (first q s)) false :: rename (shift q s) w

theorem length (w : Steps (q+s)) : (word q s w).length = w.length+1 := by
  rw [word,List.length_cons,CircuitWiring.length_rename]

open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors

theorem action (w : Steps (q+s)) :
    run (word q s w) * insert (relabel q s false) = insert (relabel q s true) * run w := by
  have h : run (rename (shift q s) w) * insert (relabel q s true) =
      insert (relabel q s true) * run w :=
    CircuitWiringInsert.run_insert (shift q s) (prepend q s true) (inside q s true) (outside q s true) w
  rw [← h]
  ext j i : 1
  obtain ⟨v,rfl⟩ := (basis _).surjective i
  rw [OwfCommit.NativeResponseSectors.multiply_insert,
    OwfCommit.NativeResponseSectors.multiply_insert,relabel_basis,relabel_basis,word,
    SimulatorCoinsInitColumn.x_step _ _ _ (head q s false v) j,flip]

end
end OwfCommit.CircuitBasis.Total
