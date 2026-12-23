import V19ReversibleTransducerIO
import V19UniformInverter

/-! Construct the machine's unary-prefixed input from the physical OWF
register. Each initial work wire is zero, a fixed one, or a copy of one bit. -/
namespace OwfCommit.V19ReversibleOWFInput

open V19UniformWordMachine V19ReversibleTransducerSemantics V19ReversibleTransducerStep
open V19ReversibleTransducerLogic (Test eval)

open private OwfCommit.V19ReversibleTransducerIO.on OwfCommit.V19ReversibleTransducerIO.copy
  OwfCommit.V19ReversibleTransducerIO.readCell_outside
  OwfCommit.V19ReversibleTransducerIO.bankContents_start from V19ReversibleTransducerIO

local notation "on" => OwfCommit.V19ReversibleTransducerIO.on
local notation "copy" => OwfCommit.V19ReversibleTransducerIO.copy

@[simp] private theorem on_arity (n : ℕ) : (on : Test n).literals.length = 0 := rfl

@[simp] private theorem copy_arity {n : ℕ} (i : Fin n) : (copy i).literals.length = 1 := rfl

private def inputTests (n i : ℕ) (data : Bool) : List (Test n) :=
  if valid : i < n+1+n then
    if data then
      if head : i < n then [on]
      else if term : i = n then []
      else [copy ⟨i-(n+1),by omega⟩]
    else [on]
  else []

private def initWire (P : Program) (n cap : ℕ) : Wire P cap → List (Test n)
  | .inl q => if q = some 0 then [on] else []
  | .inr (.inl k,i,data) => if k = 0 then inputTests n i.val data else []
  | .inr (.inr _,_,_) => []

/-- Initial tests for a circuit whose external input is just the (n) OWF bits. -/
def init (P : Program) (n cap : ℕ) : Fin (width P cap) → List (Test n) :=
  initWire P n cap ∘ (coord P cap).symm

private theorem init_coord (P : Program) (n cap : ℕ) (w : Wire P cap) :
    init P n cap (coord P cap w) = initWire P n cap w := by simp [init]

private theorem unary_length (n : ℕ) : (V19GateStream.unary n).length = n+1 := by
  simp [V19GateStream.unary]

private theorem inputTests_exact (n i : ℕ) (data : Bool) (x : Bits n) :
    eval (inputTests n i data) x = readCell (V19UniformInverter.inputWord n x) i data := by
  by_cases valid : i < n+1+n
  · cases data with
    | false =>
      have bound : i < (V19UniformInverter.inputWord n x).length := by simpa using valid
      rw [readCell,List.getElem?_eq_getElem bound]
      simp [inputTests,valid]
    | true =>
      by_cases head : i < n
      · have before : i < (V19GateStream.unary n).length := by rw [unary_length]; omega
        have prefixRead : (V19UniformInverter.inputWord n x)[i]? = some true := by
          rw [V19UniformInverter.inputWord,List.getElem?_append_left before,V19GateStream.unary]
          rw [List.getElem?_append_left (by simpa using head)]
          simp [head]
        rw [readCell,prefixRead]
        simp [inputTests,valid,head]
      · by_cases term : i = n
        · subst i
          have bound : n < (V19GateStream.unary n).length := by rw [unary_length]; omega
          have terminator : (V19UniformInverter.inputWord n x)[n]? = some false := by
            rw [V19UniformInverter.inputWord,List.getElem?_append_left bound,V19GateStream.unary,
              List.getElem?_append_right (by simp)]
            simp
          rw [readCell,terminator]
          simp [inputTests,valid,eval]
        · have after : (V19GateStream.unary n).length ≤ i := by rw [unary_length]; omega
          have suffix : i-(n+1) < n := by omega
          have value : (V19UniformInverter.inputWord n x)[i]? = some (x ⟨i-(n+1),suffix⟩) := by
            rw [V19UniformInverter.inputWord,List.getElem?_append_right after,unary_length]
            simp [suffix]
          rw [readCell,value]
          simp [inputTests,valid,head,term]
  · have outside : (V19UniformInverter.inputWord n x).length ≤ i := by
      rw [V19UniformInverter.inputWord_length]
      omega
    simp [inputTests,valid,OwfCommit.V19ReversibleTransducerIO.readCell_outside _ _ _ outside,eval]

/-- The original unpadded input and the generated unary prefix initialize
exactly the same stack slots as the word-machine encoding. -/
theorem init_exact (P : Program) (n cap : ℕ) (x : Bits n) :
    (fun j => eval (init P n cap j) x) =
      encode P cap (Snapshot.start P (V19UniformInverter.inputWord n x)) := by
  funext j
  obtain ⟨w,rfl⟩ := (coord P cap).surjective j
  rw [init_coord,encode_coord]
  rcases w with q | ⟨bank,i,data⟩
  · by_cases h : q = some 0
    · simp [initWire,encodeWire,Snapshot.start,Snapshot.ofConfig,Program.start,h]
    · simp [initWire,encodeWire,Snapshot.start,Snapshot.ofConfig,Program.start,h,Ne.symm h,eval]
  · rcases bank with k | _ | _
    · change eval (initWire P n cap (.inr (.inl k,i,data))) x = readCell
        (bankContents (Snapshot.start P (V19UniformInverter.inputWord n x)) (.inl k)) i.val data
      rw [OwfCommit.V19ReversibleTransducerIO.bankContents_start]
      by_cases kzero : k = 0
      · simp [initWire,kzero,inputTests_exact]
      · simp [initWire,kzero,readCell,eval]
    · simp [initWire,encodeWire,bankContents,Snapshot.start,Snapshot.ofConfig,readCell,eval]
    · simp [initWire,encodeWire,bankContents,Snapshot.start,Snapshot.ofConfig,readCell,eval]

theorem init_count (P : Program) (n cap : ℕ) (j : Fin (width P cap)) :
    (init P n cap j).length ≤ 1 := by
  obtain ⟨w,rfl⟩ := (coord P cap).surjective j
  rw [init_coord]
  rcases w with q | ⟨bank,i,data⟩
  · by_cases h : q = some 0 <;> simp [initWire,h]
  · rcases bank with k | _
    · by_cases kzero : k = 0
      · cases data <;>
          by_cases valid : i.val < n+1+n <;> by_cases head : i.val < n <;> by_cases term : i.val = n <;>
          simp [initWire,kzero,inputTests,valid,head,term]
      · simp [initWire,kzero]
    · simp [initWire]

theorem init_arity (P : Program) (n cap : ℕ) (j : Fin (width P cap))
    (t : Test n) (mem : t ∈ init P n cap j) : t.literals.length ≤ 1 := by
  obtain ⟨w,rfl⟩ := (coord P cap).surjective j
  rw [init_coord] at mem
  rcases w with q | ⟨bank,i,data⟩
  · by_cases h : q = some 0 <;> simp_all [initWire]
  · rcases bank with k | _
    · by_cases kzero : k = 0
      · cases data <;>
          by_cases valid : i.val < n+1+n <;> by_cases head : i.val < n <;> by_cases term : i.val = n <;>
          simp_all [initWire,inputTests]
      · simp [initWire,kzero] at mem
    · simp [initWire] at mem

end OwfCommit.V19ReversibleOWFInput
