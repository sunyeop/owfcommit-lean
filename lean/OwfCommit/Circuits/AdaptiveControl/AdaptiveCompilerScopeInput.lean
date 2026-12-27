import OwfCommit.Circuits.AdaptiveControl.AdaptiveCompilerScope

/-! The same verifier clock also limits how much of a serialized public
graph can reach the deterministic gate controller. -/
namespace OwfCommit.AdaptiveCompilerScope

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol
open AdaptiveVerifierProgram AdaptiveVerifierQuery

namespace Input

open UniformWordMachine (Config Instruction Machine Result)
set_option backward.isDefEq.respectTransparency false

private abbrev StackProgram := UniformWordMachine.Program

private def agree {P : StackProgram} (fuel : ℕ) (a b : Config P) : Prop :=
  a.label = b.label ∧ ∀ i : Fin (P.extraStacks + 1),
    (a.cells[i.val]'i.isLt).take fuel = (b.cells[i.val]'i.isLt).take fuel

private theorem take_less {x y : List Bool} {f g : ℕ}
    (same : x.take f = y.take f) (less : g ≤ f) : x.take g = y.take g := by
  simpa only [List.take_take,min_eq_left less] using congrArg (List.take g) same

private theorem eval_agree (P : StackProgram) (fuel : ℕ) (a b : Config P) (same : agree fuel a b) :
    P.eval fuel a = P.eval fuel b := by
  induction fuel generalizing a b with
  | zero => rfl
  | succ fuel ih =>
    obtain ⟨label,cells⟩ := same
    have shared (i : Fin (P.extraStacks+1)) :
        (a.cells[i.val]'i.isLt).take fuel = (b.cells[i.val]'i.isLt).take fuel :=
      take_less (cells i) (Nat.le_succ _)
    rw [UniformWordMachine.Program.eval,UniformWordMachine.Program.eval]
    simp only [UniformWordMachine.Program.step,← label]
    cases op : P.table[a.label.val]'a.label.isLt with
    | halt => rfl
    | jump next =>
      simp only
      rw [ih {a with label := next} {b with label := next} ⟨rfl,shared⟩]
    | emit bit next =>
      simp only
      rw [ih {a with label := next} {b with label := next} ⟨rfl,shared⟩]
    | push s bit next =>
      simp only
      apply congrArg (Option.map (Result.prepend none))
      apply ih _ _
      refine ⟨rfl,fun i => ?_⟩
      by_cases pos : s.val = i.val
      · obtain rfl : s = i := Fin.ext pos
        cases fuel with
        | zero => simp
        | succ f => simpa only [Vector.getElem_set,ite_eq_left_of_eq_true,List.take_succ_cons,List.cons.injEq,true_and]
            using take_less (cells s) (by omega : f ≤ f+2)
      · simpa only [Vector.getElem_set,ite_eq_right pos] using shared i
    | pop s empty zero one =>
      have front := cells s
      cases first : a.cells[s.val]'s.isLt with
      | nil =>
        cases second : b.cells[s.val]'s.isLt with
        | nil =>
          simp only [first,second]
          rw [ih {a with label := empty} {b with label := empty} ⟨rfl,shared⟩]
        | cons head tail => simp [first,second] at front
      | cons head tail =>
        cases second : b.cells[s.val]'s.isLt with
        | nil => simp [first,second] at front
        | cons bit rest =>
          have read : head = bit ∧ tail.take fuel = rest.take fuel := by
            simpa only [first,second,List.take_succ_cons,List.cons.injEq] using front
          obtain ⟨rfl,eq⟩ := read
          simp only [first,second]
          apply congrArg (Option.map (Result.prepend none))
          apply ih _ _
          refine ⟨rfl,fun i => ?_⟩
          by_cases pos : s.val = i.val
          · simpa only [Vector.getElem_set,ite_eq_left pos] using eq
          · simpa only [Vector.getElem_set,ite_eq_right pos] using shared i

theorem run_take (M : Machine) (n : ℕ) (x y : List Bool)
    (same : x.take (M.fuel n) = y.take (M.fuel n)) : M.run n x = M.run n y := by
  apply eval_agree
  refine ⟨rfl,fun i => ?_⟩
  by_cases h : i = 0 <;> simp [UniformWordMachine.Program.start,h,same]

open private OwfCommit.AdaptiveVerifierQuery.Query.encodePhase from OwfCommit.Circuits.AdaptiveControl.AdaptiveVerifierQuery

theorem abort_query_take (A : AdaptiveVerifierProgram.Program) (J : Round) (hist : History J.h)
    (big : A.gates.fuel J.n ≤ J.h * J.h) :
    (request J hist .abort).encode.take (A.gates.fuel J.n) =
      ([true,true] ++ List.replicate (A.gates.fuel J.n) true).take (A.gates.fuel J.n) := by
  let k := A.gates.fuel J.n
  have enough : k ≤ (RoundInput.input J).length := by
    rw [RoundInput.input_length]
    omega
  simp only [request,Query.encode,OwfCommit.AdaptiveVerifierQuery.Query.encodePhase]
  let body := RoundInput.input J
  change k ≤ body.length at enough
  change ([true,true] ++ (GraphWire.frame body ++ _)).take k =
    ([true,true] ++ List.replicate k true).take k
  have enoughHeader : k ≤ ([true,true] ++ List.replicate body.length true).length := by simp; omega
  simp only [GraphWire.frame,List.append_assoc]
  rw [← List.append_assoc [true,true],List.take_append_of_le_length enoughHeader]
  simp only [List.take_append,List.take_replicate]
  have rest : k - [true,true].length ≤ k := Nat.sub_le _ _
  rw [min_eq_left (rest.trans enough),min_eq_left rest]

/-- In a quadratic-size frame the unary header can consume the entire
verifier clock. At a fixed memory dimension the terminal block is then
independent of all graph bits and all public history. -/
theorem terminal_independent (A : AdaptiveVerifierProgram.Program) (n h d : ℕ)
    (G H : Graph h) (i : Fin (SequentialSoundness.logSquaredRounds n)) (a b : History h)
    (big : A.gates.fuel n ≤ h*h) :
    terminal A (request ⟨n,h,G,d,i⟩ a .abort) = terminal A (request ⟨n,h,H,d,i⟩ b .abort) := by
  have same := run_take A.gates n (request ⟨n,h,G,d,i⟩ a .abort).encode
    (request ⟨n,h,H,d,i⟩ b .abort).encode
    ((abort_query_take A ⟨n,h,G,d,i⟩ a big).trans (abort_query_take A ⟨n,h,H,d,i⟩ b big).symm)
  have loaded : load A (request ⟨n,h,G,d,i⟩ a .abort) = load A (request ⟨n,h,H,d,i⟩ b .abort) := by
    change SharedOpeningProgram.adaptive A n d (request ⟨n,h,G,d,i⟩ a .abort).encode =
      SharedOpeningProgram.adaptive A n d (request ⟨n,h,H,d,i⟩ b .abort).encode
    unfold SharedOpeningProgram.adaptive
    rw [same]
  cases left : load A (request ⟨n,h,G,d,i⟩ a .abort) with
  | none =>
    have right := loaded.symm.trans left
    simp only [terminal,left,right]
    rfl
  | some W =>
    have right := loaded.symm.trans left
    simp only [terminal,left,right]

end Input
end OwfCommit.AdaptiveCompilerScope
