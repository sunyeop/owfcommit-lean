import OwfCommit.Circuits.Gates.GateStream

/-! A fixed finite-state pass marks instruction boundaries in the original
gate stream. The flag belongs to the true instruction marker immediately
before the opcode. The terminal false marker emits a separate flag. -/
namespace OwfCommit.OpcodeBoundaries

open GateStream FiniteGateSet

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

inductive Count where
  | one | two | three
  deriving DecidableEq, Fintype

inductive State where
  | marker
  | first
  | second (a : Bool)
  | third (a b : Bool)
  | inverse (count : Count)
  | operand (count : Count)
  | closed
  | invalid
  deriving DecidableEq, Fintype

def count : Bool → Bool → Bool → Option Count
  | false, false, _ => some .one
  | false, true, false => some .one
  | false, true, true => some .two
  | true, false, false => some .three
  | _, _, _ => none

def decrement : Count → State
  | .one => .marker
  | .two => .operand .one
  | .three => .operand .two

def step : State → Bool → State
  | .marker, b => if b then .first else .closed
  | .first, a => .second a
  | .second a, b => .third a b
  | .third a b, c => (count a b c).elim .invalid .inverse
  | .inverse k, _ => .operand k
  | .operand k, b => if b then .operand k else decrement k
  | .closed, _ => .closed
  | .invalid, _ => .invalid

def emit : State → Bool → Bool × Bool
  | .marker, b => (b,!b)
  | _, _ => (false,false)

/-- Each input bit drives one transition and gets two output flags. After
the terminator neither flag is set on the remaining suffix. -/
def scan : State → List Bool → List (Bool × Bool) × State
  | a, [] => ([],a)
  | a, b::rest =>
    let tail := scan (step a b) rest
    (emit a b :: tail.1,tail.2)

def flags (stream : List Bool) : List Bool := (scan .marker stream).1.map Prod.fst

def endFlags (stream : List Bool) : List Bool := (scan .marker stream).1.map Prod.snd

@[simp] theorem scan_length (a : State) (stream : List Bool) : (scan a stream).1.length = stream.length := by
  induction stream generalizing a with
  | nil => rfl
  | cons b rest ih => simp only [scan,List.length_cons,ih]

@[simp] theorem flags_length (stream : List Bool) : (flags stream).length = stream.length := by
  rw [flags,List.length_map,scan_length]

@[simp] theorem endFlags_length (stream : List Bool) : (endFlags stream).length = stream.length := by
  rw [endFlags,List.length_map,scan_length]

theorem scan_append (a : State) (x y : List Bool) :
    scan a (x++y) = ((scan a x).1 ++ (scan (scan a x).2 y).1,(scan (scan a x).2 y).2) := by
  induction x generalizing a with
  | nil => simp [scan]
  | cons b x ih => simp only [List.cons_append,scan,ih]

private theorem closed_scan (x : List Bool) : scan .closed x = (List.replicate x.length (false,false),.closed) := by
  induction x with
  | nil => rfl
  | cons b x ih => simp only [scan,step,emit,ih,List.length_cons,List.replicate_succ]

private theorem operand_scan (k : Count) (j : ℕ) :
    scan (.operand k) (unary j) = (List.replicate (j+1) (false,false),decrement k) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [unary,List.replicate_succ,List.cons_append] at ih ⊢
    simp only [scan,step,emit,ite_true,ih]

open private OwfCommit.GateStream.Opcode.bits from OwfCommit.Circuits.Gates.GateStream

@[simp] private theorem unary_length (w : ℕ) : (unary w).length = w+1 := by simp [unary]

private theorem opcode_scan (s : RawStep) :
    scan .first (encodeStep s) = (List.replicate (encodeStep s).length (false,false),.marker) := by
  obtain ⟨g,inv⟩ := s
  cases g <;> simp only [encodeStep,OwfCommit.GateStream.Opcode.bits,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,List.cons_append,scan,step,count,emit,Option.elim_some,
    scan_append,operand_scan,decrement,List.length_cons,List.length_append,unary_length,
    List.replicate_succ,List.replicate_add,List.nil_append]

/-- The expected running offsets of the initial markers, in program order. -/
def offsets : List RawStep → List ℕ
  | [] => []
  | s::rest => 0 :: (offsets rest).map (fun k => 1+(encodeStep s).length+k)

def expected : List RawStep → List (Bool × Bool)
  | [] => [(false,true)]
  | s::rest => (true,false) :: (List.replicate (encodeStep s).length (false,false) ++ expected rest)

def annotated : List RawStep → List (Option RawStep)
  | [] => [none]
  | s::rest => some s :: (List.replicate (encodeStep s).length none ++ annotated rest)

@[simp] theorem annotated_length (ops : List RawStep) : (annotated ops).length = (encodeWord ops).length := by
  induction ops with
  | nil => rfl
  | cons s rest ih => simp only [annotated,encodeWord,List.length_cons,List.length_append,List.length_replicate,ih]

@[simp] theorem annotated_filter (ops : List RawStep) : (annotated ops).filterMap id = ops := by
  induction ops with
  | nil => rfl
  | cons s rest ih =>
    simp only [annotated,List.filterMap_cons_some (rfl : id (some s) = some s),List.filterMap_append,
      List.filterMap_replicate_of_none (rfl : id (none : Option RawStep) = none),List.nil_append,ih]

/-- Every byte belonging to an instruction, including the inverse bit and
the unary operands, leaves the two markers clear. -/
theorem scan_encoded (ops : List RawStep) (tail : List Bool) :
    scan .marker (encodeWord ops ++ tail) =
      (expected ops ++ List.replicate tail.length (false,false),.closed) := by
  induction ops with
  | nil => simp [encodeWord,scan,step,emit,expected,closed_scan]
  | cons s ops ih =>
    simp only [encodeWord,List.cons_append,scan,step,ite_true,emit,expected,List.append_assoc]
    rw [scan_append,opcode_scan,ih]
    rfl

theorem closes (ops : List RawStep) (tail : List Bool) : (scan .marker (encodeWord ops ++ tail)).2 = .closed := by
  rw [scan_encoded]

theorem flags_annotated (ops : List RawStep) (tail : List Bool) :
    flags (encodeWord ops ++ tail) = (annotated ops).map Option.isSome ++ List.replicate tail.length false := by
  have head (ops : List RawStep) : (expected ops).map Prod.fst = (annotated ops).map Option.isSome := by
    induction ops with
    | nil => rfl
    | cons s rest ih => simp only [expected,annotated,List.map_cons,List.map_append,List.map_replicate,ih,
        Option.isSome_some,Option.isSome_none]
  simp only [flags,scan_encoded,List.map_append,List.map_replicate,head]

theorem annotated_suffix (ops : List RawStep) (tail : List Bool) (k : ℕ) (s : RawStep)
    (atMarker : (annotated ops)[k]? = some (some s)) :
    ∃ rest, (encodeWord ops ++ tail).drop (k+1) = encodeStep s ++ rest := by
  induction ops generalizing k with
  | nil => cases k <;> simp [annotated] at atMarker
  | cons j ops ih =>
    cases k with
    | zero =>
      have same : j = s := by simpa [annotated] using atMarker
      exact ⟨encodeWord ops ++ tail,by simp [encodeWord,List.append_assoc,same]⟩
    | succ k =>
      simp only [annotated,List.getElem?_cons_succ] at atMarker
      by_cases low : k < (encodeStep j).length
      · rw [List.getElem?_append_left (by simpa using low)] at atMarker
        simp [low] at atMarker
      · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt low),List.length_replicate] at atMarker
        obtain ⟨rest,bytes⟩ := ih (k-(encodeStep j).length) atMarker
        refine ⟨rest,?_⟩
        simp only [encodeWord,List.cons_append,List.drop_succ_cons,List.append_assoc]
        rw [List.drop_append,List.drop_of_length_le (by omega : (encodeStep j).length ≤ k+1),List.nil_append]
        rwa [show k+1-(encodeStep j).length = k-(encodeStep j).length+1 by omega]

theorem endFlags_encoded (ops : List RawStep) (tail : List Bool) :
    endFlags (encodeWord ops ++ tail) =
      List.replicate ((encodeWord ops).length-1) false ++ true::List.replicate tail.length false := by
  rw [endFlags,scan_encoded]
  have ends (ops : List RawStep) : (expected ops).map Prod.snd =
      List.replicate ((encodeWord ops).length-1) false ++ [true] := by
    induction ops with
    | nil => rfl
    | cons s ops ih =>
      have positive : 0 < (encodeWord ops).length := by cases ops <;> simp [encodeWord]
      simp only [expected,List.map_cons,List.map_append,List.map_replicate,ih,encodeWord,
        List.length_cons,List.length_append,Nat.add_sub_cancel]
      rw [show (encodeStep s).length + (encodeWord ops).length =
        ((encodeStep s).length+((encodeWord ops).length-1))+1 by omega]
      simp only [List.replicate_succ,List.replicate_add,List.append_assoc,List.cons_append]
  simp only [List.map_append,List.map_replicate,ends,List.append_assoc,List.cons_append,List.nil_append]

private theorem marked_iff (ops : List RawStep) (tail : List Bool) (k : ℕ) :
    ((expected ops).map Prod.fst ++ List.replicate tail.length false)[k]? = some true ↔ k ∈ offsets ops := by
  induction ops generalizing k with
  | nil => cases k <;> simp [expected,offsets,List.getElem?_replicate]
  | cons s ops ih =>
    simp only [expected,List.map_cons,List.map_append,List.map_replicate,List.cons_append,offsets,List.mem_cons]
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.getElem?_cons_succ,Nat.succ_ne_zero,false_or,List.mem_map]
      rw [List.append_assoc]
      by_cases low : k < (encodeStep s).length
      · rw [List.getElem?_append_left (by simpa using low)]
        simp only [List.getElem?_replicate,low,ite_true,Bool.false_eq_true,Option.some.injEq,false_iff]
        rintro ⟨j,_,eq⟩
        omega
      · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt low),List.length_replicate,ih]
        constructor
        · intro found
          exact ⟨_,found,by omega⟩
        · rintro ⟨j,found,eq⟩
          rwa [show k-(encodeStep s).length = j by omega]

theorem marker_iff (ops : List RawStep) (tail : List Bool) (k : ℕ) :
    (flags (encodeWord ops ++ tail))[k]? = some true ↔ k ∈ offsets ops := by
  simpa only [flags,scan_encoded,List.map_append,List.map_replicate] using marked_iff ops tail k

/-- Indexing past a marked position exposes the corresponding instruction
and the untouched remainder, as required by the opcode selector. -/
theorem instruction_suffix (ops : List RawStep) (tail : List Bool) (k : ℕ) (member : k ∈ offsets ops) :
    ∃ s ∈ ops, ∃ rest, (encodeWord ops ++ tail).drop (k+1) = encodeStep s ++ rest := by
  induction ops generalizing k with
  | nil => simp [offsets] at member
  | cons s ops ih =>
    simp only [offsets,List.mem_cons,List.mem_map] at member
    rcases member with rfl | ⟨j,where_,rfl⟩
    · exact ⟨s,List.mem_cons_self ..,encodeWord ops++tail,by simp [encodeWord,List.append_assoc]⟩
    · obtain ⟨next,inside,rest,bytes⟩ := ih j where_
      refine ⟨next,List.mem_cons_of_mem s inside,rest,?_⟩
      simp only [encodeWord,List.cons_append,List.drop_succ_cons,List.append_assoc]
      rw [List.drop_append,List.drop_of_length_le (by omega : (encodeStep s).length ≤ 1+(encodeStep s).length+j),List.nil_append]
      rw [show 1+(encodeStep s).length+j-(encodeStep s).length = j+1 by omega,bytes]

end OwfCommit.OpcodeBoundaries
