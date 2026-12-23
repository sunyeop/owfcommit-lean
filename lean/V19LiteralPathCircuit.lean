import V19LiteralPathCircuitSemantics
import V19LiteralPathCircuitLogic
import V19LiteralPathCircuitCost

/-! Reversible dynamic programming for a finite graph with literal bit labels.
The immutable input lanes carry presence and data. Each pair of layers first
checks occurrences, then combines incoming occurrences with Boolean OR. -/
namespace OwfCommit.V19LiteralPathCircuit

open V19LiteralGateLanguage (Edge Path)
open V19LiteralPathCircuitSemantics
open V19LiteralPathCircuitLogic (anyTest clear on copy testOfLiterals)
open V19ReversibleTransducerLogic (Test eval)
open V19ReversibleTransducerSchedule (Network decodedBits)
open SimulatorCost V19FiniteGateSet
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

abbrev InputWire (m : ℕ) := Fin m ⊕ Fin m
abbrev inputWidth (m : ℕ) := m+m
def inputCoord (m : ℕ) : InputWire m ≃ Fin (inputWidth m) := finSumFinEquiv

abbrev Wire (m S : ℕ) (edges : List (Edge (Fin S))) :=
  InputWire m ⊕ (Vertex m S ⊕ (Occurrence m edges ⊕ Vertex m S))

abbrev width (m S : ℕ) (edges : List (Edge (Fin S))) :=
  inputWidth m + ((m+1)*S+((m+1)*edges.length+(m+1)*S))

def coord (m S : ℕ) (edges : List (Edge (Fin S))) : Wire m S edges ≃ Fin (width m S edges) :=
  let c := (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv
  let d := (Equiv.sumCongr finProdFinEquiv c).trans finSumFinEquiv
  (Equiv.sumCongr (inputCoord m) d).trans finSumFinEquiv

abbrev inputLane {m S : ℕ} {edges : List (Edge (Fin S))} (i : InputWire m) : Wire m S edges := .inl i
abbrev reachLane {m S : ℕ} {edges : List (Edge (Fin S))} (v : Vertex m S) : Wire m S edges := .inr (.inl v)
abbrev matchLane {m S : ℕ} {edges : List (Edge (Fin S))} (o : Occurrence m edges) : Wire m S edges :=
  .inr (.inr (.inl o))
abbrev endLane {m S : ℕ} {edges : List (Edge (Fin S))} (v : Vertex m S) : Wire m S edges := .inr (.inr (.inr v))

def vertices (m S : ℕ) : List (Vertex m S) := (List.finRange (m+1)).flatMap fun p =>
  (List.finRange S).map fun s => (p,s)

@[simp] theorem mem_vertices {m S : ℕ} (v : Vertex m S) : v ∈ vertices m S := by
  exact List.mem_flatMap.mpr ⟨v.1,List.mem_finRange _,List.mem_map.mpr ⟨v.2,List.mem_finRange _,rfl⟩⟩

def inputBits {m : ℕ} (present data : Bits m) : Bits (inputWidth m) :=
  Sum.elim present data ∘ (inputCoord m).symm

def encoded {m S : ℕ} {edges : List (Edge (Fin S))} (x : Wire m S edges → Bool) : Bits (width m S edges) :=
  x ∘ (coord m S edges).symm

@[simp] theorem encoded_at {m S : ℕ} {edges : List (Edge (Fin S))} (x : Wire m S edges → Bool)
    (i : Wire m S edges) : encoded x (coord m S edges i) = x i := by simp [encoded]

@[simp] theorem inputBits_at {m : ℕ} (present data : Bits m) (i : InputWire m) :
    inputBits present data (inputCoord m i) = Sum.elim present data i := by simp [inputBits]

private theorem map_nodup_wires {m S : ℕ} {edges : List (Edge (Fin S))}
    (xs : List (Wire m S edges × Bool)) (distinct : (xs.map Prod.fst).Nodup) :
    ((xs.map fun x => (coord m S edges x.1,x.2)).map Prod.fst).Nodup := by
  simpa only [List.map_map,Function.comp_def] using distinct.map (coord m S edges).injective

private def checkWires {m S : ℕ} {edges : List (Edge (Fin S))}
    (xs : List (Wire m S edges × Bool)) (distinct : (xs.map Prod.fst).Nodup) : List (Test (width m S edges)) :=
  testOfLiterals (xs.map fun x => (coord m S edges x.1,x.2)) (map_nodup_wires xs distinct)

private theorem checkWires_eval {m S : ℕ} {edges : List (Edge (Fin S))}
    (xs : List (Wire m S edges × Bool)) (distinct : (xs.map Prod.fst).Nodup) (x : Wire m S edges → Bool) :
    eval (checkWires xs distinct) (encoded x) = xs.all (fun a => x a.1 == a.2) := by
  rw [checkWires,V19LiteralPathCircuitLogic.testOfLiterals_eval,List.all_map]
  simp only [Function.comp_def,encoded_at]

private theorem checkWires_count {m S : ℕ} {edges : List (Edge (Fin S))}
    (xs : List (Wire m S edges × Bool)) (distinct : (xs.map Prod.fst).Nodup) :
    (checkWires xs distinct).length ≤ 1 := V19LiteralPathCircuitLogic.testOfLiterals_count _ _

private theorem checkWires_arity {m S : ℕ} {edges : List (Edge (Fin S))}
    (xs : List (Wire m S edges × Bool)) (distinct : (xs.map Prod.fst).Nodup) (t : Test (width m S edges))
    (mem : t ∈ checkWires xs distinct) : t.literals.length ≤ width m S edges :=
  V19LiteralPathCircuitLogic.testOfLiterals_arity _ _ t mem

variable {m S : ℕ} (edges : List (Edge (Fin S)))

private abbrev label (o : Occurrence m edges) : List Bool := (edgeAt edges o).label

private def position (o : Occurrence m edges) (fits : o.1.val + (label edges o).length ≤ m)
    (i : Fin (label edges o).length) : Fin m := ⟨o.1.val+i.val,by have := i.isLt; omega⟩

private theorem position_injective (o : Occurrence m edges) (fits : o.1.val + (label edges o).length ≤ m) :
    Function.Injective (position edges o fits) := by
  intro i j same
  apply Fin.ext
  have h := congrArg Fin.val same
  change o.1.val+i.val = o.1.val+j.val at h
  omega

private def presentTests (o : Occurrence m edges) (fits : o.1.val + (label edges o).length ≤ m) :
    List (Wire m S edges × Bool) :=
  (List.finRange (label edges o).length).map fun i => (inputLane (.inl (position edges o fits i)),true)

private def dataTests (o : Occurrence m edges) (fits : o.1.val + (label edges o).length ≤ m) :
    List (Wire m S edges × Bool) :=
  (List.finRange (label edges o).length).map fun i => (inputLane (.inr (position edges o fits i)),
    (label edges o).get i)

private def edgeTests (o : Occurrence m edges) (fits : o.1.val + (label edges o).length ≤ m) :
    List (Wire m S edges × Bool) :=
  (reachLane (source edges o),true)::(presentTests edges o fits ++ dataTests edges o fits)

private theorem edgeTests_distinct (o : Occurrence m edges) (fits : o.1.val + (label edges o).length ≤ m) :
    ((edgeTests edges o fits).map Prod.fst).Nodup := by
  simp only [edgeTests,List.map_cons,List.map_append,presentTests,dataTests,List.map_map,Function.comp_def]
  apply List.Nodup.cons
  · simp
  · rw [List.nodup_append]
    refine ⟨(List.nodup_finRange _).map ?_,(List.nodup_finRange _).map ?_,?_⟩
    · intro i j he; exact position_injective edges o fits (by simpa using he)
    · intro i j he; exact position_injective edges o fits (by simpa using he)
    · intro x hx y hy he
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
      cases he

private def endTests (v : Vertex m S) : List (Wire m S edges × Bool) :=
  (reachLane v,true)::(List.finRange m).map (fun i => (inputLane (.inl i),decide (i.val < v.1.val)))

private theorem endTests_distinct (v : Vertex m S) : ((endTests edges v).map Prod.fst).Nodup := by
  simp only [endTests,List.map_cons,List.map_map,Function.comp_def]
  apply List.Nodup.cons
  · simp
  · exact (List.nodup_finRange _).map (by intro i j h; simpa using h)

def endAt (present : Bits m) (p : Fin (m+1)) : Bool :=
  (List.finRange m).all fun i => present i == decide (i.val < p.val)

private def fromOccurrences (v : Vertex m S) : List (Occurrence m edges) :=
  (occurrences m edges).filter fun o => decide (target edges o = some v)

private def initialWire (start : Fin S) : Wire m S edges → List (Test (inputWidth m))
  | .inl i => copy (inputCoord m i)
  | .inr (.inl v) => if seed m start v then on _ else clear _
  | .inr (.inr _) => clear _

private def advanceWire (start : Fin S) (finish : Fin S → Bool) :
    Wire m S edges → List (Test (width m S edges))
  | .inl i => copy (coord m S edges (inputLane i))
  | .inr (.inl v) =>
    if seed m start v then on _ else anyTest ((fromOccurrences edges v).map fun o => coord m S edges (matchLane o))
  | .inr (.inr (.inl o)) =>
    if fits : o.1.val + (label edges o).length ≤ m then
      checkWires (edgeTests edges o fits) (edgeTests_distinct edges o fits) else clear _
  | .inr (.inr (.inr v)) =>
    if finish v.2 then checkWires (endTests edges v) (endTests_distinct edges v) else clear _

def network (start : Fin S) (finish : Fin S → Bool) : Network (inputWidth m) (width m S edges) 1 :=
  ⟨initialWire edges start ∘ (coord m S edges).symm,
    advanceWire edges start finish ∘ (coord m S edges).symm,
    fun _ => anyTest ((vertices m S).map fun v => coord m S edges (endLane v))⟩

private def initialState (start : Fin S) (present data : Bits m) : Wire m S edges → Bool
  | .inl i => Sum.elim present data i
  | .inr (.inl v) => seed m start v
  | .inr (.inr _) => false

private def isPresent {g : List (Edge (Fin S))} (x : Wire m S g → Bool) : Bits m := fun i => x (inputLane (.inl i))
private def bitData {g : List (Edge (Fin S))} (x : Wire m S g → Bool) : Bits m := fun i => x (inputLane (.inr i))
private def reached {g : List (Edge (Fin S))} (x : Wire m S g → Bool) (v : Vertex m S) : Bool := x (reachLane v)

private def advanceState (start : Fin S) (finish : Fin S → Bool) (x : Wire m S edges → Bool) :
    Wire m S edges → Bool
  | .inl i => x (inputLane i)
  | .inr (.inl v) => seed m start v || (fromOccurrences edges v).any (fun o => x (matchLane o))
  | .inr (.inr (.inl o)) =>
    if o.1.val + (label edges o).length ≤ m then
      reached x (source edges o) && live edges (isPresent x) (bitData x) o else false
  | .inr (.inr (.inr v)) => finish v.2 && (reached x v && endAt (isPresent x) v.1)

private theorem initial_eq (start : Fin S) (finish : Fin S → Bool) (present data : Bits m) :
    V19ReversibleTransducerSchedule.computed (network edges start finish) (inputBits present data) =
      encoded (initialState edges start present data) := by
  funext i
  obtain ⟨w,rfl⟩ := (coord m S edges).surjective i
  simp only [V19ReversibleTransducerSchedule.computed,network,Function.comp_apply,Equiv.symm_apply_apply,encoded_at]
  rcases w with i | (v | w)
  · simp [initialWire,initialState]
  · cases h : seed m start v <;> simp [initialWire,initialState,h]
  · simp [initialWire,initialState]

private theorem occurrence_eval (o : Occurrence m edges) (fits : o.1.val + (label edges o).length ≤ m)
    (x : Wire m S edges → Bool) :
    eval (checkWires (edgeTests edges o fits) (edgeTests_distinct edges o fits)) (encoded x) =
      (reached x (source edges o) && live edges (isPresent x) (bitData x) o) := by
  rw [checkWires_eval]
  have atPos (i : Fin (label edges o).length) : o.1.val + i.val < m := (position edges o fits i).isLt
  apply Bool.eq_iff_iff.mpr
  simp only [edgeTests,List.all_cons,List.all_append,presentTests,dataTests,List.all_map,Bool.and_eq_true,
    List.all_eq_true,Function.comp_def,beq_iff_eq,List.mem_finRange,true_implies,reached,live_eq]
  constructor
  · rintro ⟨h,ready,read⟩
    exact ⟨h,fun i => ⟨atPos i,ready i,read i⟩⟩
  · rintro ⟨h,matchBits⟩
    exact ⟨h,fun i => (matchBits i).choose_spec.1,fun i => (matchBits i).choose_spec.2⟩

private theorem advance_eq (start : Fin S) (finish : Fin S → Bool) (x : Wire m S edges → Bool) :
    V19ReversibleTransducerSchedule.advanceBits (network edges start finish) (encoded x) =
      encoded (advanceState edges start finish x) := by
  funext i
  obtain ⟨w,rfl⟩ := (coord m S edges).surjective i
  simp only [V19ReversibleTransducerSchedule.advanceBits,network,Function.comp_apply,
    Equiv.symm_apply_apply,encoded_at]
  rcases w with i | (v | (o | v))
  · simp [advanceWire,advanceState]
  · cases h : seed m start v <;>
      simp [advanceWire,advanceState,h,List.any_map,Function.comp_def]
  · by_cases fit : o.1.val+(label edges o).length ≤ m
    · simp only [advanceWire,dite_eq_left fit,advanceState,ite_eq_left fit,occurrence_eval]
    · simp [advanceWire,advanceState,fit]
  · cases h : finish v.2
    · simp [advanceWire,advanceState,h]
    · simp [advanceWire,advanceState,h,checkWires_eval,endTests,List.all_map,Function.comp_def,reached,endAt,isPresent]

private theorem advance_inputs (start : Fin S) (finish : Fin S → Bool) (x : Wire m S edges → Bool) :
    isPresent (advanceState edges start finish x) = isPresent x ∧
      bitData (advanceState edges start finish x) = bitData x := ⟨rfl,rfl⟩

private theorem advance_twice (start : Fin S) (finish : Fin S → Bool) (x : Wire m S edges → Bool) :
    reached (advanceState edges start finish (advanceState edges start finish x)) =
      advance edges start (isPresent x) (bitData x) (reached x) := by
  funext v
  simp only [reached,advanceState,advance,fromOccurrences,List.any_filter]
  congr 1
  apply List.any_congr rfl
  intro o
  by_cases ends : target edges o = some v
  · have sizes := (target_position ends).1
    have fit : o.1.val+(label edges o).length ≤ m := by
      have := v.1.isLt
      unfold label
      omega
    simp only [ends,decide_true,Bool.true_and,ite_eq_left fit]
    exact Bool.and_comm _ _
  · simp [ends]

private theorem iterate_inputs (start : Fin S) (finish : Fin S → Bool) (x : Wire m S edges → Bool) (t : ℕ) :
    isPresent ((advanceState edges start finish)^[t] x) = isPresent x ∧
      bitData ((advanceState edges start finish)^[t] x) = bitData x := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(advance_inputs edges start finish _).1.trans ih.1,
      (advance_inputs edges start finish _).2.trans ih.2⟩

private theorem iterate_reached (start : Fin S) (finish : Fin S → Bool) (present data : Bits m) (t : ℕ) :
    reached ((advanceState edges start finish)^[2*t] (initialState edges start present data)) =
      (advance edges start present data)^[t] (seed m start) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.mul_succ,show 2*t+2 = (2*t+1)+1 by omega,Function.iterate_succ_apply',
      Function.iterate_succ_apply',Function.iterate_succ_apply',advance_twice,ih]
    rw [(iterate_inputs edges start finish _ (2*t)).1,(iterate_inputs edges start finish _ (2*t)).2]
    rfl

private theorem iterate_state (start : Fin S) (finish : Fin S → Bool) (x : Wire m S edges → Bool) (t : ℕ) :
    (V19ReversibleTransducerSchedule.advanceBits (network edges start finish))^[t] (encoded x) =
      encoded ((advanceState edges start finish)^[t] x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,advance_eq]

/-- Finish exactly where the public presence lane ends. Every bit position is checked. -/
def accepts (start : Fin S) (finish : Fin S → Bool) (present data : Bits m) : Bool :=
  (vertices m S).any fun v => finish v.2 &&
    (((advance edges start present data)^[m] (seed m start)) v && endAt present v.1)

theorem decodedBits_accepts (start : Fin S) (finish : Fin S → Bool) (present data : Bits m) (j : Fin 1) :
    decodedBits (network edges start finish) (2*m+1) (inputBits present data) j =
      accepts edges start finish present data := by
  unfold decodedBits
  rw [initial_eq,iterate_state,Function.iterate_succ_apply']
  simp only [network,V19LiteralPathCircuitLogic.anyTest_eval,List.any_map,Function.comp_def,encoded_at,
    advanceState,accepts,iterate_reached,(iterate_inputs edges start finish _ (2*m)).1]
  rfl

theorem accepts_iff (positive : ∀ e ∈ edges, e.label ≠ [])
    (start : Fin S) (finish : Fin S → Bool) (present data : Bits m) :
    accepts edges start finish present data = true ↔
      ∃ v : Vertex m S, finish v.2 = true ∧
        (∃ k, GridPath edges start present data k v) ∧ endAt present v.1 = true := by
  simp only [accepts,List.any_eq_true,mem_vertices,Bool.and_eq_true,true_and,reach_iff_gridPath edges positive]

/-- The original list is accepted exactly when some accepting state is
reached by consuming every bit of that list. -/
theorem accepts_raw_iff (positive : ∀ e ∈ edges, e.label ≠ []) (start : Fin S) (finish : Fin S → Bool)
    (raw : List Bool) (fits : raw.length ≤ m) :
    accepts edges start finish (listPresent m raw) (listData m raw) = true ↔
      ∃ s : Fin S, finish s = true ∧ Path edges start s raw := by
  have atEnd (p : Fin (m+1)) : endAt (listPresent m raw) p = true ↔ raw.length = p.val := by
    rw [← present_width_iff raw fits p]
    simp [endAt,List.all_eq_true]
  simp only [accepts,List.any_eq_true,mem_vertices,true_and,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨p,s⟩,ok,reach,final⟩
    have ep : p = (⟨raw.length,by omega⟩ : Fin (m+1)) := Fin.ext ((atEnd p).mp final).symm
    subst p
    exact ⟨s,ok,(endpoint_iff_path edges positive start s raw fits).mp reach⟩
  · rintro ⟨s,ok,path⟩
    exact ⟨(⟨raw.length,by omega⟩,s),ok,(endpoint_iff_path edges positive start s raw fits).mpr path,
      (atEnd ⟨raw.length,by omega⟩).mpr rfl⟩

abbrev qubits : ℕ := V19ReversibleTransducerSchedule.size (inputWidth m) (width m S edges) 1 (2*m+1)

def compile (start : Fin S) (finish : Fin S → Bool) : List (Step gates (2^(qubits (m := m) edges))) :=
  V19ReversibleTransducerSchedule.compile (network edges start finish) (2*m+1)

def registers (present data : Bits m) (z : Bits 1) : Bits (qubits (m := m) edges) :=
  V19ReversibleTransducerSchedule.initialBits (inputBits present data) z

/-- All work wires are restored. The result is XORed into the supplied output. -/
theorem run_entry (start : Fin S) (finish : Fin S → Bool) (present data : Bits m) (z : Bits 1)
    (a : Bits (qubits (m := m) edges)) :
    run (compile edges start finish) (basis _ a) (basis _ (registers edges present data z)) =
      if a = registers edges present data (fun j => xor (z j) (accepts edges start finish present data)) then 1 else 0 := by
  unfold compile registers
  rw [V19ReversibleTransducerSchedule.compile_entry]
  simp only [decodedBits_accepts]

def rawRegisters (m : ℕ) (raw : List Bool) (z : Bits 1) : Bits (qubits (m := m) edges) :=
  registers edges (listPresent m raw) (listData m raw) z

open scoped Classical in
/-- The emitted word computes the original path predicate on the raw string,
with the padded lanes and all workspace restored. -/
theorem run_raw_entry (positive : ∀ e ∈ edges, e.label ≠ []) (start : Fin S) (finish : Fin S → Bool)
    (raw : List Bool) (fits : raw.length ≤ m) (z : Bits 1) (a : Bits (qubits (m := m) edges)) :
    run (compile edges start finish) (basis _ a) (basis _ (rawRegisters edges m raw z)) =
      if a = rawRegisters edges m raw (fun j => xor (z j) (decide (∃ s : Fin S,
          finish s = true ∧ Path edges start s raw))) then 1 else 0 := by
  have decision : accepts edges start finish (listPresent m raw) (listData m raw) =
      decide (∃ s : Fin S, finish s = true ∧ Path edges start s raw) :=
    Bool.eq_iff_iff.mpr ((accepts_raw_iff edges positive start finish raw fits).trans
      (Iff.of_eq decide_eq_true_eq.symm))
  unfold rawRegisters
  rw [run_entry,decision]

private theorem initial_count (start : Fin S) (w : Wire m S edges) :
    (initialWire edges start w).length ≤ 1 := by
  rcases w with i | (v | w)
  · simp [initialWire,copy,testOfLiterals]
  · cases h : seed m start v <;> simp [initialWire,h,on,clear,testOfLiterals]
  · simp [initialWire,clear]

private theorem advance_count (start : Fin S) (finish : Fin S → Bool) (w : Wire m S edges) :
    (advanceWire edges start finish w).length ≤ 2 := by
  rcases w with i | (v | (o | v))
  · simp [advanceWire,copy,testOfLiterals]
  · cases h : seed m start v
    · simpa only [advanceWire,h,Bool.false_eq_true,ite_false] using
        V19LiteralPathCircuitLogic.anyTest_count ((fromOccurrences edges v).map fun o => coord m S edges (matchLane o))
    · simp [advanceWire,h,on,testOfLiterals]
  · by_cases fit : o.1.val + (label edges o).length ≤ m
    · rw [advanceWire,dite_eq_left fit]
      exact (checkWires_count _ _).trans (by decide)
    · simp [advanceWire,fit,clear]
  · cases h : finish v.2
    · simp [advanceWire,h,clear]
    · simpa [advanceWire,h] using (checkWires_count (endTests edges v) (endTests_distinct edges v)).trans (by decide : 1 ≤ 2)

private theorem test_width {d : ℕ} (t : Test d) : t.literals.length ≤ d := by
  simpa only [List.length_map,Fintype.card_fin] using t.nodup.length_le_card

/-- Polynomial bound in input width, state count and edge count. Each addressed
test has at most `width` controls and every layer has at most two tests per wire. -/
theorem compile_length (start : Fin S) (finish : Fin S → Bool) :
    let d := width m S edges
    (compile (m := m) edges start finish).length ≤
      2*(V19LiteralPathCircuitCost.gateCoefficient d * d +
        (2*m+1)*(V19LiteralPathCircuitCost.gateCoefficient d * (d*2))) +
        V19LiteralPathCircuitCost.gateCoefficient d * 2 := by
  let d := width m S edges
  apply V19LiteralPathCircuitCost.compile_length (network edges start finish) (2*m+1) d d (d*2) 2
  · have h := V19LiteralPathCircuitCost.sum_length_le (network edges start finish).initial 1
      (fun i => initial_count edges start ((coord m S edges).symm i))
    simpa only [Nat.mul_one] using h
  · exact V19LiteralPathCircuitCost.sum_length_le _ 2
      (fun i => advance_count edges start finish ((coord m S edges).symm i))
  · have h := V19LiteralPathCircuitCost.sum_length_le (network (m := m) edges start finish).result 2
      (fun _ => V19LiteralPathCircuitLogic.anyTest_count ((vertices m S).map fun v => coord m S edges (endLane v)))
    simpa only [Nat.one_mul] using h
  · intro _ t _
    exact (test_width t).trans (Nat.le_add_right _ _)
  · intro _ t _; exact test_width t
  · intro _ t _; exact test_width t

end OwfCommit.V19LiteralPathCircuit
