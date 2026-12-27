import OwfCommit.Simulation.VerifierInput.Field

/-! A bounded pass over a gate list. State space is linear in the input size even on invalid and truncated streams. -/
namespace OwfCommit.VerifierInputWalk

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift source extended)
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine Result)
open HonestImplementationBits (len width)
open WordAlgorithmPredicate (Checks branch natEq natLt iteWord transfer)
open WordAlgorithmSum (numEq)
open WordAlgorithmEqual (words)
open WordAlgorithmFrame (leading leading_pack)
open WordAlgorithmScan (prefixLen wrap project)
open WordAlgorithmSequence (serial chunk total cost Data)
open FiniteGateSet
open GateStream (Block rawStep encodeStep encodeWord)
open SimulatorCost (Step)
open VerifierInputField (tag flag after gate peek first suffix unary)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

abbrev Steps (p : ℕ) := List (Step gates (2^p))
abbrev Cursor (p : ℕ) := Steps p × Word

def piece (p : ℕ) (v : Word) : Steps p :=
  if (encodeStep (peek v)).length ≤ v.length then (decodeStep p (peek v)).toList else []

def next {p : ℕ} (s : Cursor p) : Cursor p :=
  let v := s.2.drop 1
  if flag s.2 then (s.1 ++ piece p v, v.drop (encodeStep (peek v)).length) else s

abbrev walk {p : ℕ} (s : Cursor p) (k : ℕ) := next^[k] s

def read (p : ℕ) (v : Word) : Cursor p :=
  let s := walk (p := p) ([],v) v.length
  (s.1,s.2.drop 1)

theorem piece_raw (p : ℕ) (v : Word) :
    (piece p v).map rawStep =
      if (encodeStep (peek v)).length ≤ v.length then
        if (peek v).gate.valid p then [peek v] else []
      else [] := by
  have val : (peek v).gate.valid p = (decodeStep p (peek v)).isSome := by
    simp [Raw.valid,decodeStep]
  rw [piece,val]
  split
  · cases h : decodeStep p (peek v) with
    | none => rfl
    | some g => simp [GateStreamPaddingBytecode.rawStep_of_decodeStep h]
  · rfl

def weight {p : ℕ} (s : Cursor p) := total encodeStep (s.1.map rawStep) + 2*s.2.length

theorem piece_size (p : ℕ) (v : Word) :
    total encodeStep ((piece p v).map rawStep) +
      2*(v.drop (encodeStep (peek v)).length).length ≤ 2*(v.length+1) := by
  rw [piece_raw,List.length_drop]
  split_ifs <;> simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,cost] <;> omega

theorem weight_next {p : ℕ} (s : Cursor p) : weight (next s) ≤ weight s := by
  rw [next]
  split
  · rename_i h
    have pos : 0 < s.2.length := by
      cases e : s.2 with
      | nil => rw [e] at h; contradiction
      | cons b t => simp
    have a := piece_size p (s.2.drop 1)
    have len : (s.2.drop 1).length = s.2.length-1 := List.length_drop
    rw [len] at a
    simp only [weight,List.map_append,WordAlgorithmSequence.total_append]
    omega
  · exact le_rfl

theorem weight_walk (p : ℕ) (v : Word) (k : ℕ) : weight (walk (p := p) ([],v) k) ≤ 2*v.length := by
  induction k with
  | zero => exact (Nat.zero_add _).le
  | succ k ih =>
    rw [walk,Function.iterate_succ_apply']
    exact (weight_next _).trans ih

theorem next_ok {p : ℕ} (l : Steps p) (s : Step gates (2^p)) (v : Word) :
    next (p := p) (l,true :: (encodeStep (rawStep s) ++ v)) = (l ++ [s],v) := by
  simp only [next,VerifierInputField.flag_cons,ite_true,List.drop_succ_cons,List.drop_zero,
    piece,VerifierInputField.peek_ok,List.length_append,Nat.le_add_right,GateStream.decodeStep_rawStep,
    List.drop_left]
  rfl

theorem walk_ok {p : ℕ} (l a : Steps p) (t : Word) (k : ℕ) (enough : a.length ≤ k) :
    walk (p := p) (l,encodeWord (a.map rawStep) ++ t) k = (l ++ a,false::t) := by
  induction a generalizing l k with
  | nil =>
    rw [List.append_nil]
    change (next (p := p))^[k] (l,false::t) = _
    exact Function.iterate_fixed (f := next (p := p)) (x := (l,false::t)) rfl k
  | cons s a ih =>
    cases k with
    | zero => simp at enough
    | succ k =>
      simp only [List.map_cons,encodeWord,List.cons_append,List.append_assoc,walk,
        Function.iterate_succ_apply,next_ok]
      have e := ih (l ++ [s]) k (by simpa using enough)
      rw [walk] at e
      rw [e]
      simp

theorem room_word (a : List RawStep) : a.length < (encodeWord a).length := by
  induction a with
  | nil => decide
  | cons s l ih => simp only [encodeWord,List.length_cons,List.length_append]; omega

theorem read_ok {p : ℕ} (a : Steps p) (t : Word) :
    read p (encodeWord (a.map rawStep) ++ t) = (a,t) := by
  have en := room_word (a.map rawStep)
  rw [List.length_map] at en
  unfold read
  rw [walk_ok [] a t _ (by rw [List.length_append]; omega)]
  rfl

end OwfCommit.VerifierInputWalk
