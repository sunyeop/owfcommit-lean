import OwfCommit.Circuits.AdaptiveControl.AdaptiveInstructionLayerDictionary
import OwfCommit.Machines.ReversibleTransducerLogic
import OwfCommit.Machines.ReversibleTransducerStream

/-! Read a single addressed instruction directly from its original bit
stream. Arbitrary bytes may follow the instruction. The decoding word
is reversible and compares polynomially many fixed prefixes. -/
namespace OwfCommit.AdaptiveOpcode

open ClassicalInteraction SimulatorCost FiniteGateSet GateStream ReversibleTransducerLogic
open AdaptiveInstructionLayerDictionary (instructions instructions_complete entry)
open AdaptiveInstructionLayer (oneHot)
open private OwfCommit.GateStream.Read.result OwfCommit.GateStream.readStep OwfCommit.GateStream.readStep_encode from OwfCommit.Circuits.Gates.GateStream

private def rawList (q : ℕ) := (instructions q).map rawStep
abbrev Count (q : ℕ) := (instructions q).length

/-- Pick the first physical dictionary entry carrying these bytes. -/
def index {q : ℕ} (s : Step gates (2^q)) : Fin (Count q) :=
  ⟨(rawList q).idxOf (rawStep s), by
    have mem : rawStep s ∈ rawList q := List.mem_map.mpr ⟨s,instructions_complete s,rfl⟩
    simpa [rawList,Count] using List.idxOf_lt_length_of_mem mem⟩

theorem instruction_index {q : ℕ} (s : Step gates (2^q)) : (instructions q).get (index s) = s := by
  have mem : rawStep s ∈ rawList q := List.mem_map.mpr ⟨s,instructions_complete s,rfl⟩
  have eq := List.getElem_idxOf (List.idxOf_lt_length_of_mem mem)
  have rawEq : rawStep ((instructions q).get (index s)) = rawStep s := by
    simpa only [rawList,List.getElem_map,List.get_eq_getElem,index] using eq
  exact Option.some.inj (by simpa only [decodeStep_rawStep] using congrArg (decodeStep q) rawEq)

private def test {m : ℕ} (stream : List Bool) (fits : stream.length ≤ m) : Test m where
  literals := (List.finRange stream.length).map (fun i => (i.castLE fits,stream.get i))
  nodup := by
    rw [List.map_map]
    exact (List.nodup_finRange _).map (fun i j h => Fin.ext (congrArg (fun u : Fin m => u.val) h))

private theorem test_true {m : ℕ} (code : List Bool) (fits : code.length ≤ m) (x : Bits m) :
    (test code fits).eval x = true ↔ ∀ i : Fin code.length, x (i.castLE fits) = code.get i := by
  simp [Test.eval,test,List.all_map,List.all_eq_true]

private theorem test_prefix {m : ℕ} (code : List Bool) (fits : code.length ≤ m) (x : Bits m) :
    (test code fits).eval x = true ↔ code <+: List.ofFn x := by
  rw [test_true,List.prefix_iff_getElem]
  constructor
  · intro eq
    refine ⟨by simpa using fits,fun i hi => ?_⟩
    exact (by simpa using (eq ⟨i,hi⟩).symm)
  · rintro ⟨_,eq⟩ i
    simpa [Fin.castLE] using (eq i.val i.isLt).symm

private theorem unique_step {q : ℕ} (s t : Step gates (2^q)) (suffix : Message)
    (h : encodeStep (rawStep s) <+: encodeStep (rawStep t) ++ suffix) : s = t := by
  obtain ⟨tail,eq⟩ := h
  have parsed := congrArg (fun u => OwfCommit.GateStream.Read.result (OwfCommit.GateStream.readStep u)) eq
  simp only [OwfCommit.GateStream.readStep_encode,Option.some.injEq,Prod.mk.injEq] at parsed
  exact Option.some.inj (by simpa only [decodeStep_rawStep] using congrArg (decodeStep q) parsed.1)

def tests (q m : ℕ) (i : Fin (Count q)) : List (Test m) :=
  let s := (instructions q).get i
  let code := encodeStep (rawStep s)
  if i = index s then
    if h : code.length ≤ m then [test code h] else []
  else []

theorem decoded {q m : ℕ} (s : Step gates (2^q)) (x : Bits m) (tail : Message)
    (starts : List.ofFn x = encodeStep (rawStep s) ++ tail) :
    (fun i => eval (tests q m i) x) = oneHot (index s) := by
  funext i
  let t := (instructions q).get i
  let c := encodeStep (rawStep t)
  by_cases key : i = index s
  · subst i
    have fits : (encodeStep (rawStep s)).length ≤ m := by
      have len := congrArg List.length starts
      simp only [List.length_ofFn,List.length_append] at len
      omega
    simp only [tests,instruction_index,ite_true,dite_eq_left fits,eval,Bool.xor_false,oneHot,decide_true]
    exact (test_prefix _ fits x).2 ⟨tail,starts.symm⟩
  · have ne : oneHot (index s) i = false := by simp [oneHot,key]
    rw [ne]
    change eval (if i = index t then (if fit : c.length ≤ m then [test c fit] else []) else []) x = false
    by_cases canonical : i = index t
    · rw [ite_eq_left canonical]
      split
      · rename_i fit
        simp only [eval,Bool.xor_false]
        cases flag : (test c fit).eval x with
        | false => rfl
        | true =>
          have h := (test_prefix c fit x).1 flag
          rw [starts] at h
          have same := unique_step t s tail h
          exact (key (canonical.trans (congrArg index same))).elim
      · rfl
    · rw [ite_eq_right canonical]
      rfl

theorem at_most_one (q m : ℕ) (i : Fin (Count q)) : (tests q m i).length ≤ 1 := by
  simp only [tests]
  split <;> first | split <;> simp | simp

theorem operands_bounded (q m : ℕ) (i : Fin (Count q)) (t : Test m) (member : t ∈ tests q m i) :
    t.literals.length ≤ 4+3*q := by
  simp only [tests] at member
  split at member
  · split at member
    · obtain rfl := List.mem_singleton.mp member
      simpa [test] using ReversibleTransducerStream.encodeStep_length_le ((instructions q).get i)
    · contradiction
  · contradiction

def decoder {q m reg : ℕ} (L : Layout reg m (Count q)) := word L (tests q m)

/-- Each dictionary entry has at most one comparison of at most four
header bits and three unary wire addresses. -/
theorem decoder_length {q m reg : ℕ} (L : Layout reg m (Count q)) : (decoder L).length ≤
    (2*(4+3*q)+(4+3*q+1)^3)*(2*(3*q+q*q+q*(q*q))) := by
  have lens : (∑ i : Fin (Count q), (tests q m i).length) ≤ 2*(3*q+q*q+q*(q*q)) := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin (Count q)) _ => at_most_one q m i
    exact (by simpa using h : (∑ i : Fin (Count q), (tests q m i).length) ≤ Count q).trans
      (AdaptiveInstructionLayerDictionary.instructions_length q)
  exact (word_length L (tests q m) (4+3*q) (operands_bounded q m)).trans (Nat.mul_le_mul_left _ lens)

noncomputable section
/-- The physical decoder XORs the single addressed instruction into its
output flags and restores the scratch. The input may be a suffix of a
longer serialized program. -/
theorem decode_output {q m reg : ℕ} (L : Layout reg m (Count q)) (b : Bits reg)
    (s : Step gates (2^q)) (tail : Message) (starts : List.ofFn (read L b) = encodeStep (rawStep s) ++ tail)
    (i : Fin (Count q)) :
    apply L (tests q m) b (L.output i) = xor (b (L.output i)) (oneHot (index s) i) := by
  rw [apply_output,congrFun (decoded s _ tail starts) i]

theorem column {q m reg : ℕ} (L : Layout reg m (Count q)) (a b : Bits reg) :
    run (decoder L) (basis reg a) (basis reg b) = if a = apply L (tests q m) b then 1 else 0 :=
  ReversibleTransducerLogic.entry L _ a b

end
end OwfCommit.AdaptiveOpcode
