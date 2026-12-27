import OwfCommit.OneWayness.UniformInverter

/-! Exact basis preparation by X gates on an arbitrary classical input. The first wire is the readout flag. -/
namespace OwfCommit.NormalizationBasis

open FiniteGateSet SimulatorCost UniformInverter
open scoped ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {q : ℕ}

def switches (b : Bits q) (l : List (Fin q)) : List (PhysicalStep q) :=
  l.flatMap fun i => if b i then [stepOf (.x i) false] else []

def blank (b : Bits q) (l : List (Fin q)) : Bits q := fun i => if i ∈ l then false else b i

theorem column (b : Bits q) (l : List (Fin q)) (ok : l.Nodup) (j : Fin (2^q)) :
    run (switches b l) j (basis q (blank b l)) = if j = basis q b then 1 else 0 := by
  induction l with
  | nil =>
    have e : blank b [] = b := by funext i; simp [blank]
    simp [switches,run,e,Matrix.one_apply]
  | cons i l ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp ok
    cases e : b i with
    | false =>
      have same : blank b (i::l) = blank b l := by
        funext k
        by_cases h : k = i
        · simp [h,blank,e]
        · simp [blank,h]
      rw [same,← ih nd]
      simp [switches,e]
    | true =>
      have update : Function.update (blank b (i::l)) i (!(blank b (i::l) i)) = blank b l := by
        funext k
        by_cases h : k = i
        · simp [h,blank,ne,e]
        · simp [blank,h]
      have stepAt (k : Fin (2^q)) :
          step (stepOf (.x i) false) k (basis q (blank b (i::l))) =
          if k = basis q (blank b l) then 1 else 0 := by
        obtain ⟨a,rfl⟩ := (basis q).surjective k
        rw [step_forward,x_entry,update]
        simp
      have head : switches b (i::l) = stepOf (.x i) false :: switches b l := by simp [switches,e]
      rw [head,run,Matrix.mul_apply]
      simp only [stepAt,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      exact ih nd

def block (b : Bits q) : GateStream.Block := ⟨q,switches b (List.finRange q),[],[]⟩

theorem born_exact (b : Bits q) :
    born (switches b (List.finRange q)) = PMF.pure (basis q b) := by
  have e : zeroBasis q = basis q (blank b (List.finRange q)) := by
    apply congrArg (basis q)
    funext i
    simp [blank]
  ext j
  rw [born_apply,e,column _ _ (List.nodup_finRange _)]
  by_cases h : j = basis q b <;> simp [h,PMF.pure_apply]

def layout : Readout := ⟨0,1⟩

def tagged {n : ℕ} (x : Bits n) : Bits (n+1) := Fin.cons true x

theorem read {n : ℕ} (x : Bits n) :
    runBlock .chronological layout n (block (tagged x)) = PMF.pure (some x) := by
  have fits : layout.Fits n (n+1) := by unfold Readout.Fits layout; dsimp; omega
  rw [runBlock,ite_eq_left (show layout.Fits n (block (tagged x)).qubits from fits)]
  dsimp only [blockWord,block]
  rw [List.nil_append,List.append_nil,born_exact,PMF.pure_map,Readout.read_basis _ fits]
  apply congrArg PMF.pure
  change (if tagged x 0 then some (fun i : Fin n => tagged x ⟨1+i.val,by omega⟩) else none) = _
  simp only [tagged,Fin.cons_zero,ite_true]
  apply congrArg some
  funext i
  rw [show (⟨1+i.val,by omega⟩ : Fin (n+1)) = i.succ from Fin.ext (Nat.add_comm _ _)]
  exact Fin.cons_succ ..

end

end OwfCommit.NormalizationBasis
