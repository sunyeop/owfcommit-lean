import OwfCommit.Binding.GuessCircuitCost
import OwfCommit.Arguments.Provers.RowCodec

/-! Public input to a uniform simulator generator. The verifier program is
fixed before the round. The input contains the graph, dimensions and round
number. Neither the witness nor the verifier's private state is supplied. -/
namespace OwfCommit.RoundInput

open GuessCircuitCost HamiltonianProtocol NPRowCodec SequentialSoundness
set_option quotPrecheck false

/-- Write the graph in a square array and fill entries on and below the diagonal with zeros. -/
def adjacency {h : ℕ} (G : Graph h) : List Bool :=
  List.ofFn fun i : Fin (h*h) =>
    let (u,v) := finProdFinEquiv.symm i
    if good : u < v then G ⟨(u,v),good⟩ else false

/-- Encode the security parameter, vertex count, private dimension and round number,
followed by the public adjacency array. -/
def input (J : Round) : List Bool :=
  encodeNat J.n ++ (encodeNat J.h ++ (encodeNat J.d ++
    (encodeNat J.i.val ++ adjacency J.graph)))

/-- Check the round index and array length before reconstructing the graph from its upper
triangle. -/
def parse (data : List Bool) : Option Round := do
  let (n,more) ← parseNat data
  let (h,more) ← parseNat more
  let (d,more) ← parseNat more
  let (i,graph) ← parseNat more
  if hi : i < logSquaredRounds n then
    if hg : graph.length = h*h then
      let lookup : Graph h := fun e =>
        graph[(finProdFinEquiv e.val).val]'(hg.symm ▸ (finProdFinEquiv e.val).isLt)
      pure ⟨n,h,lookup,d,⟨i,hi⟩⟩
    else none
  else none

@[simp] theorem parse_input (J : Round) : parse (input J) = some J := by
  cases J with
  | mk n h G d i =>
    have size : (adjacency G).length = h*h := List.length_ofFn
    simp [input,parse,parseNat_append,i.isLt,size]
    funext e
    change (adjacency G)[(finProdFinEquiv e.val).val] = G e
    simp only [adjacency,List.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply,e.property,dite_true]

/-- The serialized public input determines the round. -/
theorem input_injective : Function.Injective input := by
  intro J K h
  simpa only [parse_input,Option.some.injEq] using congrArg parse h

theorem input_length (J : Round) : (input J).length =
    2*(Nat.clog 2 (J.n+1) + Nat.clog 2 (J.h+1) + Nat.clog 2 (J.d+1) +
      Nat.clog 2 (J.i.val+1)) + 4 + J.h*J.h := by
  simp only [input,List.length_append,encodeNat_length,adjacency,List.length_ofFn]
  omega

private theorem log_succ (d : ℕ) : Nat.clog 2 (d+1) ≤ Nat.clog 2 d + 1 := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  have hd := Nat.le_pow_clog (by decide : 1 < 2) d
  have pos : 0 < 2 ^ Nat.clog 2 d := by positivity
  rw [pow_succ]
  omega

private theorem log_le (n : ℕ) : Nat.clog 2 (n+1) ≤ n+1 :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.lt_pow_self (by decide : 1 < 2)).le

/-- A quadratic bound in the round size covers the entire input, including the adjacency
array. -/
theorem input_length_le (J : Round) : (input J).length ≤ 16 * J.size^2 := by
  rw [input_length]
  have hn : J.n + 1 ≤ J.size := by simp [Round.size,SimulatorCost.size]; omega
  have hh : J.h + 1 ≤ J.size := by simp [Round.size,SimulatorCost.size]; omega
  have hd : Nat.clog 2 J.d + 1 ≤ J.size := by simp [Round.size,SimulatorCost.size]
  have hi := J.i.isLt.trans_le (logSquaredRounds_le J.n)
  have hs : 1 ≤ J.size := (Nat.succ_le_succ (Nat.zero_le _)).trans hn
  have grow : J.size ≤ J.size^2 := by nlinarith
  have a := (log_le J.n).trans hn
  have b := (log_le J.h).trans hh
  have c := (log_succ J.d).trans hd
  have e := (log_le J.i.val).trans ((Nat.succ_le_of_lt hi).trans (Nat.pow_le_pow_left hn 2))
  have g := Nat.mul_le_mul (Nat.le_of_succ_le hh) (Nat.le_of_succ_le hh)
  nlinarith

end OwfCommit.RoundInput
