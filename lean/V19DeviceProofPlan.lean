import V19DeviceProofLayout
import V19SlotProofCompare


/-! Restricting the relabelled operations to their encoded basis states
suffices because both restricted matrices are unitaries. -/
namespace OwfCommit.V19DeviceProof
open Matrix SimulatorCost V19FiniteGateSet
open V19CoherentProofPad (port zeros port_basis port_inj)
open V19HeavySourceEstimate.Layout (layout)
open V19CanonicalFlagCoordinates (address basis_address)
open V19GuessProofCompile (Device)
open V19WireProof (rename run_rename)
open V19DecodeProofWalk (Steps)
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {p m w : ℕ}
section
variable (fit : w+4 ≤ m)
    (i u : Fin (2^p)) (t s : Fin 3) (j v : Fin (2^w))

theorem no_selector (a : Fin (p+m)) (h : a ∉ Set.range (selectors p fit)) :
    state i t j a = state i s j a := by
  revert h
  refine Fin.addCases (fun x _ => ?_) (fun x hx => ?_) a
  · rw [memory_at,memory_at]
  by_cases h : x.val < w
  · simp only [state,Fin.append_right]
    simp [data,h]
  have h₂ : w+2 ≤ x.val := by
    by_contra! small
    apply hx
    exact ⟨⟨x.val-w,by omega⟩,Fin.ext (by simp [selectors]; omega)⟩
  rw [spare_at _ _ _ _ h₂,spare_at _ _ _ _ h₂]

theorem sel_iff :
    (∀ a, a ∉ Set.range (selectors p fit) → state i t j a = state u s v a) ↔
      finProdFinEquiv (i,j) = finProdFinEquiv (u,v) := by
  rw [Equiv.apply_eq_iff_eq,Prod.mk.injEq]
  constructor
  · intro H
    constructor
    · apply (basis p).symm.injective
      funext a
      rw [← memory_at (m := m) i t j,← memory_at (m := m) u s v]
      apply H
      rintro ⟨b,h⟩
      have : p+(w+b.val) = a.val := congrArg Fin.val h
      omega
    · apply (basis w).symm.injective
      funext a
      rw [← work_at fit i t j,← work_at fit u s v]
      apply H
      rintro ⟨b,h⟩
      have : p+(w+b.val) = p+a.val := congrArg Fin.val h
      omega
  · rintro ⟨rfl,rfl⟩
    exact no_selector fit i t s j

theorem active_iff :
    (∀ a, a ∉ Set.range (active p fit) → state i t j a = state u s v a) ↔ t = s := by
  constructor
  · intro H
    apply code.injective
    rw [← selectors_eq fit i t j,← selectors_eq fit u s v]
    funext a
    apply H
    rintro ⟨b,h⟩
    have hv := congrArg Fin.val h
    simp only [active,selectors,Function.Embedding.coeFn_mk,Fin.val_natAdd] at hv
    split_ifs at hv <;> omega
  · rintro rfl a
    refine Fin.addCases (fun x hx => ?_) (fun x hx => ?_) a
    · exact False.elim (hx ⟨⟨x.val+2,by omega⟩,Fin.ext (by simp [active])⟩)
    · have big : w ≤ x.val := by
        by_contra! small
        exact hx ⟨⟨p+x.val+2,by omega⟩,Fin.ext (by simp [active])⟩
      simp only [state,Fin.append_right]
      simp [data,show ¬ x.val < w by omega]

end

def turnWord (p : ℕ) (fit : w+4 ≤ m) : Steps (p+m) := rename (selectors p fit) prepare

theorem turn_gate (fit : w+4 ≤ m) :
    (run (turnWord p fit)).submatrix (place p fit) (place p fit) =
      gate (d := 2^p) (w := 2^w) turn 1 := by
  ext a b : 1
  obtain ⟨i,t,j,rfl⟩ := tuples a
  obtain ⟨u,s,v,rfl⟩ := tuples b
  have r : run prepare (basis 2 (code t)) (basis 2 (code s)) = turn t s :=
    congrArg (fun A : Operator 3 => A t s) prepare_entries
  rw [Matrix.submatrix_apply,at_tuple,at_tuple,turnWord,run_rename,selectors_eq,selectors_eq]
  simp only [sel_iff,r,gate,Matrix.submatrix_apply,tuple_layout,tuple_layout]
  simp [Matrix.one_apply,mul_ite]

def innerWires {k : ℕ} (p : ℕ) (fit : w+4 ≤ m) (hp : k = p) : Fin (k+w+2) ↪ Fin (p+m) :=
  (Fin.castLEEmb (show k+w+2 ≤ p+w+2 by omega)).trans (active p fit)

theorem rotation_matrix (fit : w+4 ≤ m) {k : ℕ} (hp : k = p) (g : Steps (k+w+2))
    (le : 2^p ≤ 2^k) :
    (run (rename (innerWires p fit hp) g)).submatrix (place p fit) (place p fit) =
      gate (d := 2^p) (w := 2^w) 1 ((run g).submatrix (address le) (address le)) := by
  subst k
  have eq : innerWires p fit (k := p) rfl = active p fit := by ext x; rfl
  ext a b : 1
  obtain ⟨i,t,j,rfl⟩ := tuples a
  obtain ⟨u,s,v,rfl⟩ := tuples b
  rw [Matrix.submatrix_apply,at_tuple,at_tuple,eq,run_rename,active_eq,active_eq]
  simp only [active_iff, Equiv.apply_symm_apply,Equiv.apply_symm_apply,
    gate,Matrix.submatrix_apply,tuple_layout,tuple_layout]
  simp [Matrix.one_apply,ite_mul]

variable (D : Device (2^p)) (ok : D.word.bits+4 ≤ m)

def rotationWord : Steps (p+m) :=
  rename (innerWires p ok (Nat.clog_pow _ _ Nat.one_lt_two)) D.word.forward

theorem rotation_gate :
    (run (rotationWord D ok)).submatrix (place p ok) (place p ok) = (rotation D).val := by
  have le := Nat.le_pow_clog Nat.one_lt_two (2^p)
  rw [rotationWord,rotation_matrix ok _ _ le]
  rw [V19SlotProofPlan.restrict,Matrix.mul_assoc]
  rfl

end
end OwfCommit.V19DeviceProof




/-! The first indicator is the exclusive sum of two disjoint equality
tests. Uncomputing each test leaves the output bit as the sole record. -/
namespace OwfCommit.V19DeviceProof
open Matrix SimulatorCost V19FiniteGateSet
open V19CoherentProofPad (port zeros port_basis)
open V19GaugeProof
open V19SlotProofReport (Code reports short word)
open V19SlotProofCompare (program cost check check_exact bit encoded)
open V19SlotProofToggle (action)
open V19SZKPhaseToggle
open V19GuessProofCompile (Device)
open V19SlotProofCopy (eraseRun erased)
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {q n p m k : ℕ}

theorem compare_xor (s : Fin n ↪ Fin q) (v : Bits n) (x : Bits q) (b : Bool) :
    execute (program s v) (Fin.append x (bit b)) =
      Fin.append x (bit (xor b (decide (x ∘ s = v)))) := by
  rw [← encoded,program,execute_append,execute_append,V19SlotProofCompare.altered,action,
    V19SlotProofCompare.altered,V19SlotProofCompare.involutive,V19SlotProofCompare.mask,encoded]

variable (D : Device (2^p)) (ok : D.word.bits+4 ≤ m)

def casesWires : Fin 2 ↪ Fin (p+m) where
  toFun a := if a = 0 then selectors p ok 0 else Fin.natAdd p ⟨0,by omega⟩
  inj' := by
    have h := D.word.positive
    intro x y e
    fin_cases x <;> fin_cases y <;> simp [selectors,Fin.ext_iff] at e ⊢ <;> omega

def matchCode : Code (p+m) 2 :=
  program (selectors p ok) (zeros 2) ++ program (casesWires D ok) (fun _ => true)

theorem match_cost : (matchCode D ok).length ≤ 2*cost 2 := by
  rw [matchCode,List.length_append]
  have a := V19SlotProofCompare.length (selectors p ok) (zeros 2)
  have b := V19SlotProofCompare.length (casesWires D ok) (fun _ => true)
  omega

theorem choice (i : Fin (2^p)) (t : Fin 3) (j : Fin (2^D.word.bits)) :
    xor (decide (state i t j ∘ selectors p ok = zeros 2))
      (decide (state i t j ∘ casesWires D ok = fun _ => true)) =
    flag D (tuple i t j) := by
  have first : decide (state i t j ∘ selectors p ok = zeros 2) = decide (t = 0) := by
    have h : zeros 2 = code 0 := by funext a; fin_cases a <;> rfl
    simp only [selectors_eq,h,code.injective.eq_iff]
  have firstBit : state (m := m) i t j (casesWires D ok 0) = decide (t = 2) := by
    exact congrFun (selectors_eq ok i t j) 0
  have secondBit : state (m := m) i t j (casesWires D ok 1) =
      readout D (finProdFinEquiv (i,j)) := by
    change state i t j (Fin.natAdd p ⟨0,by omega⟩ : Fin (p+m)) =
      (PermutationDecoder.binary D.word.bits).symm (finProdFinEquiv.symm
        (finProdFinEquiv (i,j))).2 ⟨0,D.word.positive⟩
    rw [Equiv.symm_apply_apply,← V19NPFastBinary.binary_eq]
    exact work_at ok i t j ⟨0,D.word.positive⟩
  have second : decide (state i t j ∘ casesWires D ok = fun _ => true) =
      (decide (t = 2) && readout D (finProdFinEquiv (i,j))) := by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq,funext_iff,Fin.forall_fin_two,
      Function.comp_apply,firstBit,secondBit,Bool.and_eq_true]
  rw [first,second]
  change _ = (decide ((V19HeavySourceEstimate.Layout.layout (2^p) (2^D.word.bits)
    (tuple i t j)).1 = 0) || (decide ((V19HeavySourceEstimate.Layout.layout (2^p)
    (2^D.word.bits) (tuple i t j)).1 = 2) && readout D
    (V19HeavySourceEstimate.Layout.layout (2^p) (2^D.word.bits) (tuple i t j)).2))
  rw [tuple_layout]
  fin_cases t <;> simp

def matchRun (time : 2*cost 2 ≤ k) : Run Bool (2^(p+m)) k 1 :=
  step (word (matchCode D ok)) (short _ (by unfold cost at time; omega)
    ((match_cost D ok).trans time)) (fun b : Bits 2 => b 0)

theorem match_exact (time : 2*cost 2 ≤ k) : Reads (place p ok) (flag D) (matchRun D ok time) := by
  refine read_step (word (matchCode D ok)) (short _ (by unfold cost at time; omega)
    ((match_cost D ok).trans time)) _ _ V19SlotProofCompare.code
    (fun b : Bits 2 => b 0) (fun _ => rfl) (reports (matchCode D ok) _ _ _ ?_)
  intro a
  obtain ⟨i,t,j,rfl⟩ := tuples a
  rw [matchCode,execute_append,V19SlotProofCompare.effect,compare_xor]
  simp only [V19SlotProofReport.state,at_tuple,Equiv.symm_apply_apply,choice]
  rfl

def blankRun (time : cost m ≤ k) (space : 2 ≤ k) : Run Bool (2^(p+m)) k 1 :=
  check (suffix p m) (zeros m) time space

theorem blank_exact (time : cost m ≤ k) (space : 2 ≤ k) :
    Reads (place p ok) (isBlank (blank D)) (blankRun time space) := by
  apply check_exact
  intro a
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective a
  rw [V19SlotProofReport.state,suffix_eq,← blank_tail D ok]
  simp [isBlank,(tail ok).injective.eq_iff]

theorem reset_exact (time : 2*m ≤ k) :
    Resets (port (p := p) rfl (zeros m)) (place p ok) (eraseRun (suffix p m) time) := by
  refine erased (suffix p m) time _ _ (tail ok) (suffix_eq ok) ?_ ?_
  · intro i j
    simp [V19SlotProofReport.state,port_basis,suffix,zeros]
  · intro i j a hx
    revert hx
    refine Fin.addCases (fun x _ => ?_) (fun x hx => ?_) a
    · simp only [V19SlotProofReport.state,place,Function.Embedding.coeFn_mk,
        Equiv.symm_apply_apply,port_basis,Fin.append_left]
    · exact False.elim (hx x rfl)

end
end OwfCommit.V19DeviceProof




/-! Assemble the six one-step operations and the eraser into an estimator.
Its per-word budget is uniform over all the estimator's histories. -/
namespace OwfCommit.V19DeviceProof
open Matrix SimulatorCost V19FiniteGateSet
open V19CoherentProofPad (port zeros)
open V19GaugeProof V19MotionProof
open V19SlotProofCompare (cost)
open V19SlotProofCopy (eraseRun)
open V19SlotProofPlan (schedule forward_exact)
open V19GuessProofCompile (Device)
open V19DecodeProofWalk (Steps)
open RecorderInstrument (applyGate)
open V19HeavySourceEstimate (estimator)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {q d p m k : ℕ}

def budget (D : Device (2^p)) (m : ℕ) : ℕ :=
  p+m+D.word.forward.length + 2*m + cost m + 128

theorem acted (g : Steps q) (e : Fin d ↪ Fin (2^q))
    (U : Matrix.unitaryGroup (Fin d) ℂ)
    (h : (run g).submatrix e e = U.val) (time : g.length ≤ k) :
    Exact e (schedule g time).plan 1 (applyGate U) :=
  forward_exact g e U (preserved e _ _ (run_unitary g) (Unitary.coe_mul_star_self U) h)

theorem inverted (g : Steps q) (e : Fin d ↪ Fin (2^q))
    (U : Matrix.unitaryGroup (Fin d) ℂ)
    (h : (run g).submatrix e e = U.val) (time : (backward g).length ≤ k) :
    Exact e (schedule (backward g) time).plan 1 (applyGate (star U)) := by
  apply acted
  rw [run_backward,← Matrix.conjTranspose_submatrix,h]
  rfl

theorem back_len (g : Steps q) : (backward g).length = g.length := by
  simp [backward]

variable (D : Device (2^p)) (ok : D.word.bits+4 ≤ m) (time : budget D m ≤ k)

include time

theorem rot_len : (rotationWord D ok).length ≤ k := by
  have h : (rotationWord D ok).length = D.word.forward.length := by
    simp [rotationWord,V19WireProof.rename]
  unfold budget at time
  omega

theorem turn_len : (turnWord p ok).length ≤ k := by
  have h : (turnWord p ok).length = 38 := by
    rw [turnWord,V19WireProof.rename,List.length_map]
    rfl
  unfold budget at time
  omega

theorem enough : p+m ≤ k ∧ cost m ≤ k ∧ 2*m ≤ k ∧ 2*cost 2 ≤ k ∧ 2 ≤ k := by
  unfold budget at time
  have h : cost 2 = 35 := rfl
  omega

def program (pairs : ℕ) :
    Run (Option (Fin (2*(pairs+1)+1))) (2^(p+m)) k (estimateTicks pairs) :=
  let lim := enough D time
  planned (port (p := p) rfl (zeros m)) ((Nat.le_add_right p m).trans lim.1) lim.1
    (schedule (rotationWord D ok) (rot_len D ok time))
    (schedule (backward (rotationWord D ok)) ((back_len _).trans_le (rot_len D ok time)))
    (schedule (turnWord p ok) (turn_len D ok time))
    (schedule (backward (turnWord p ok)) ((back_len _).trans_le (turn_len D ok time)))
    (matchRun D ok lim.2.2.2.1)
    (blankRun lim.2.1 lim.2.2.2.2)
    (eraseRun (suffix p m) lim.2.2.1) pairs

theorem exact_program (pairs : ℕ) :
    Exact (port (p := p) rfl (zeros m)) (program D ok time pairs).plan (estimateTicks pairs)
      (estimator D.dilation pairs) := by
  let lim := enough D time
  exact planned_exact D.dilation (port (p := p) rfl (zeros m))
    ((Nat.le_add_right p m).trans lim.1) lim.1 (place p ok) (blank D)
    (rotation D) (preparation D) (flag D)
    (schedule (rotationWord D ok) (rot_len D ok time))
    (schedule (backward (rotationWord D ok)) ((back_len _).trans_le (rot_len D ok time)))
    (schedule (turnWord p ok) (turn_len D ok time))
    (schedule (backward (turnWord p ok)) ((back_len _).trans_le (turn_len D ok time)))
    (matchRun D ok lim.2.2.2.1)
    (blankRun lim.2.1 lim.2.2.2.2)
    (eraseRun (suffix p m) lim.2.2.1) pairs (entry_blank D ok)
    (projected D) (initialized D)
    (acted _ _ _ (rotation_gate D ok) _)
    (inverted _ _ _ (rotation_gate D ok) _)
    (match_exact D ok _)
    (acted _ _ _ (turn_gate ok) _)
    (inverted _ _ _ (turn_gate ok) _)
    (blank_exact D ok _ _)
    (reset_exact D ok _)

end
end OwfCommit.V19DeviceProof
