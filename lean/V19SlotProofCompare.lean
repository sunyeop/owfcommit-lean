import V19SlotProofReport

/-! Compare any chosen block to a fixed string while revealing only
the equality bit, even on entangled inputs. -/
namespace OwfCommit.V19SlotProofCompare

open ClassicalInteraction V19FiniteGateSet V19GaugeProof V19SZKPhaseToggle
open V19CoherentProofPad (zeros)
open V19SlotProofReport (Code state word short reports)
open V19SlotProofToggle (toggles clean action)
open V19OpeningNativeControl (bits dataWire)
open V19FiniteFlagPhase (reversibleWord_length)
open scoped Classical
open private OwfCommit.V19SZKPhaseReflection.not_all_aux from V19SZKPhaseReflection
open private OwfCommit.V19OpeningNativeControl.data_eq from V19OpeningNativeControl

noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {n q m d : ℕ} (s : Fin n ↪ Fin q) (v : Bits n)

def allWires := (List.finRange n).map s

def flipWires := ((List.finRange n).filter v).map s

theorem all_distinct : (allWires s).Nodup :=
  (List.nodup_finRange n).map s.injective

theorem flip_distinct : (flipWires s v).Nodup :=
  ((List.nodup_finRange n).filter v).map s.injective

def alter (x : Bits q) : Bits q := fun i => if i ∈ flipWires s v then !(x i) else x i

def flip := ((flipWires s v).map dataWire).map xToggle

theorem altered (x : Bits q) (b : Bool) :
    execute (flip s v) (bits b x) = bits b (alter s v x) := by
  have nodup : ((flipWires s v).map dataWire).Nodup :=
    (flip_distinct s v).map (fun i j h => (OwfCommit.V19OpeningNativeControl.data_eq i j).mp h)
  have neg (i : Fin (q+2)) : execute (flip s v) (bits b x) i =
      if i ∈ (flipWires s v).map dataWire then !(bits b x i) else bits b x i :=
    OwfCommit.V19SZKPhaseReflection.not_all_aux xToggle
      (fun _ _ => by simp [xToggle,Toggle.apply,V19SZKPhaseToggle.update]) _ nodup _ i
  funext i
  refine Fin.addCases (fun j => ?_) (fun j : Fin 2 => ?_) i
  · change execute _ _ (dataWire j) = bits _ _ (dataWire j)
    rw [neg]
    simp [List.mem_map,OwfCommit.V19OpeningNativeControl.data_eq,alter]
  · have off : Fin.natAdd q j ∉ (flipWires s v).map dataWire := by
      intro h
      obtain ⟨a,_,eq⟩ := List.mem_map.mp h
      have e : a.val = q + j.val := congrArg Fin.val eq
      omega
    rw [neg,ite_eq_right off]
    simp [bits]

theorem involutive (x : Bits q) : alter s v (alter s v x) = x := by
  funext i
  unfold alter
  split <;> simp

theorem mask (x : Bits q) : clean (allWires s) (alter s v x) = decide (x ∘ s = v) := by
  have mem (i : Fin n) : s i ∈ flipWires s v ↔ v i = true := by
    simp [flipWires,List.mem_map,s.injective.eq_iff]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,funext_iff]
  simp only [clean,allWires,List.all_map,List.all_eq_true,List.mem_finRange,
    forall_true_left,Function.comp_apply,alter,mem]
  apply forall_congr'
  intro i
  cases v i <;> cases x (s i) <;> decide

def program : Code q 2 :=
  flip s v ++ toggles (allWires s) (all_distinct s) ++ flip s v

def cost (n : ℕ) := 4*n + (n+1)^3

theorem length : (program s v).length ≤ cost n := by
  have h := V19SlotProofToggle.length (allWires s) (all_distinct s)
  have bound := List.length_filter_le v (List.finRange n)
  simp only [program,flip,flipWires,V19SlotProofToggle.word,reversibleWord_length,List.length_append,
    List.length_map,allWires,List.length_finRange,cost] at h bound ⊢
  omega

def bit (b : Bool) : Bits 2 := ![b,false]

theorem encoded (b : Bool) (x : Bits q) : bits b x = Fin.append x (bit b) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j : Fin 2 => ?_) i
  · simp [bits]
  · fin_cases j <;> simp [bits,bit]

theorem effect (x : Bits q) :
    execute (program s v) (Fin.append x (zeros 2)) = Fin.append x (bit (decide (x ∘ s = v))) := by
  have zero : zeros 2 = bit false := by funext i; fin_cases i <;> rfl
  rw [zero,← encoded,program,execute_append,execute_append,altered,action,altered,
    involutive,mask,Bool.false_xor,encoded]

def code : Bool ↪ Bits 2 := ⟨bit,fun _ _ h => congrFun h 0⟩

def check (time : cost n ≤ m) (space : 2 ≤ m) : Run Bool (2^q) m 1 :=
  step (word (program s v)) (short _ space ((length s v).trans time)) (fun b : Bits 2 => b 0)

theorem check_exact (time : cost n ≤ m) (space : 2 ≤ m) (e : Fin d ↪ Fin (2^q))
    (read : Fin d → Bool) (values : ∀ i, (state (e i) ∘ s = v) ↔ read i = true) :
    Reads e read (check s v time space) := by
  refine read_step (word (program s v)) (short _ space ((length s v).trans time)) e read code
    (fun b : Bits 2 => b 0) (fun _ => rfl) (reports (program s v) e e (code ∘ read) ?_)
  intro i
  have eq : decide (state (e i) ∘ s = v) = read i := by
    rw [Bool.eq_iff_iff,decide_eq_true_eq,values]
  rw [effect,eq]
  rfl

end
end OwfCommit.V19SlotProofCompare
