import OwfCommit.Circuits.Gates.CanonicalPhaseWords

/-! Contiguous tails of the workspace controls after each recursive
split. A node is described by five unary counters. -/
namespace OwfCommit.RewindCompilerTree

open FiniteGateSet CanonicalFlagCoordinates CanonicalPhaseWords
open SZKPhaseToggle FiniteFlagPhase
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

structure Node where
  head : ℕ
  start : ℕ
  count : ℕ
  target : ℕ
  spare : ℕ

def Node.left (N : Node) : Node :=
  ⟨N.head,N.start,(N.count+1)/2,N.spare,N.target⟩

def Node.right (N : Node) : Node :=
  ⟨N.spare,N.start+(N.count+1)/2,N.count/2,N.target,N.head⟩

def Node.controls (N : Node) := N.head :: List.range' N.start N.count

def Node.Fits (N : Node) (q : ℕ) :=
  N.head < q ∧ N.start+N.count ≤ q ∧ N.target < q ∧ N.spare < q

theorem smaller (N : Node) (h : 2 ≤ N.count) :
    N.left.count < N.count ∧ N.right.count < N.count := by
  unfold Node.left Node.right
  dsimp
  omega

theorem stays {N : Node} {q : ℕ} (h : N.Fits q) : N.left.Fits q ∧ N.right.Fits q := by
  simp only [Node.Fits,Node.left,Node.right] at *
  omega

def Node.gates (N : Node) : List Raw :=
  if N.count = 0 then [.cnot N.head N.target]
  else if N.count = 1 then [.toffoli N.head N.start N.target]
  else
    let a := N.left.gates
    let b := N.right.gates
    a ++ b ++ a ++ b
termination_by N.count
decreasing_by
  all_goals
    obtain ⟨one,two⟩ := smaller N (by omega)
    assumption

theorem gates_many {N : Node} (h : 2 ≤ N.count) :
    N.gates = N.left.gates ++ N.right.gates ++ N.left.gates ++ N.right.gates := by
  rw [Node.gates,ite_eq_right (by omega : N.count ≠ 0),ite_eq_right (by omega : N.count ≠ 1)]

def root (p t : ℕ) : Node := ⟨p+2,p+3,t-1,0,1⟩

theorem root_fits (p t : ℕ) (h : 0 < t) : (root p t).Fits (p+t+2) := by
  simp only [Node.Fits,root]
  omega

theorem addresses (a n : ℕ) :
    (List.finRange n).map (fun i => a + i.val) = List.range' a n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ,List.map_cons,List.map_map,List.range'_succ]
    simp only [Fin.val_zero,Nat.add_zero, Function.comp_def,Fin.val_succ]
    rw [← ih]
    simp [Nat.add_comm,Nat.add_left_comm]
theorem coordinates (p t : ℕ) :
    (workspaceControls p t).map Fin.val = List.range' (p+2) t := by
  rw [workspaceControls,List.map_map]
  exact addresses (p+2) t
theorem root_controls (p t : ℕ) (h : 0 < t) :
    (workspaceControls p t).map Fin.val = (root p t).controls := by
  rw [coordinates]
  cases t with
  | zero => omega
  | succ n => rw [List.range'_succ]; rfl
theorem left_controls (N : Node) :
    N.controls.take ((N.count+1)/2+1) = N.left.controls := by
  simp only [Node.controls,Node.left,List.take_succ_cons]
  have split : List.range' N.start N.count =
      List.range' N.start ((N.count+1)/2) ++
      List.range' (N.start+1*((N.count+1)/2)) (N.count/2) := by
    rw [List.range'_append, show (N.count+1)/2+N.count/2 = N.count by omega]
  rw [split]
  congr 1
  exact List.take_left' (by simp)
theorem right_controls (N : Node) :
    N.spare :: N.controls.drop ((N.count+1)/2+1) = N.right.controls := by
  simp only [Node.controls,Node.right,List.drop_succ_cons,List.drop_range',Nat.mul_one]
  rw [show N.count-(N.count+1)/2 = N.count/2 by omega]

/-- Forget wire bounds after the mathematical circuit has been fixed.
The two-address base case uses distinctness of the controls. -/
theorem gates_eq {q : ℕ} (N : Node) (cs : List (Fin q)) (b s : Fin q)
    (nd : (b :: s :: cs).Nodup) (controls : cs.map Fin.val = N.controls)
    (target : b.val = N.target) (spare : s.val = N.spare) :
    (borrowed cs b s nd).map (fun g => (lowerToggle g).raw) = N.gates := by
  induction N using (measure fun M : Node => M.count).wf.induction generalizing cs b s with
  | h N ih =>
    have len : cs.length = N.count + 1 := by
      have z := congrArg List.length controls
      simpa [Node.controls] using z
    by_cases small : cs.length ≤ 2
    · rw [borrowed,dite_eq_left small,Node.gates]
      obtain ⟨a,tail,rfl,ha,ht⟩ := List.map_eq_cons_iff.mp controls
      by_cases z : N.count = 0
      · have emp : tail = [] := by simpa [z] using ht
        subst tail
        simp [z,lowerToggle,Local.raw,ha,target]
      · have o : N.count = 1 := by omega
        rw [o,List.range'_succ] at ht
        obtain ⟨x,xs,rfl,hx,hxs⟩ := List.map_eq_cons_iff.mp ht
        have emp : xs = [] := by simpa using hxs
        subst xs
        have sep : a ≠ x := by simpa using (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
        simp [o,lowerToggle,sep,Local.raw,ha,hx,target]
    · have h : 2 ≤ N.count := by omega
      have l : (cs.take (cs.length/2+1)).map Fin.val = N.left.controls := by
        rw [List.map_take,controls,len,left_controls]
      have r : (s :: cs.drop (cs.length/2+1)).map Fin.val = N.right.controls := by
        rw [List.map_cons,List.map_drop,controls,len,spare,right_controls]
      have ne : cs.take (cs.length/2+1) ≠ [] := by
        intro eq
        simp [eq,Node.controls] at l
      have first : ((cs.take (cs.length/2+1)).head ne).val = N.head := by
        have eq := List.head_map (f := Fin.val) (l := cs.take (cs.length/2+1)) (by simpa only [ne_eq,List.map_eq_nil_iff] using ne)
        rw [← eq]
        simp [l,Node.controls,Node.left]
      have A := ih N.left (smaller N h).1 (cs.take (cs.length/2+1)) s b
      have B := ih N.right (smaller N h).2 (s :: cs.drop (cs.length/2+1)) b ((cs.take (cs.length/2+1)).head ne)
      rw [borrowed,dite_eq_right small,gates_many h]
      dsimp only
      simp only [List.map_append]
      congr 1
      · congr 1
        · congr 1
          · exact A _ l spare target
          · exact B _ r target first
        · exact A _ l spare target
      · exact B _ r target first

theorem root_eq (p t : ℕ) (h : 0 < t) :
    (borrowed (workspaceControls p t) (cleanBit p t) (spareBit p t) (controls_nodup p t)).map
      (fun g => (lowerToggle g).raw) = (root p t).gates :=
  gates_eq _ _ _ _ _ (root_controls p t h) rfl rfl

theorem root_length (p t : ℕ) (h : 0 < t) :
    (root p t).gates.length ≤ (t+1)^3 := by
  rw [← root_eq p t h,List.length_map]
  simpa [workspaceControls] using
    borrowed_length_le (workspaceControls p t) (cleanBit p t) (spareBit p t) (controls_nodup p t)

theorem nonempty (N : Node) : 0 < N.gates.length := by
  induction N using (measure fun M : Node => M.count).wf.induction with
  | h N ih =>
    by_cases h : 2 ≤ N.count
    · have one := ih N.left (smaller N h).1
      rw [gates_many h]
      simp only [List.length_append]
      omega
    · rw [Node.gates]
      rcases (show N.count = 0 ∨ N.count = 1 by omega) with z|z <;> simp [z]

end OwfCommit.RewindCompilerTree
