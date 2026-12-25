import V19TargetProofPairing
import V19FreshProofRead

/-! Compacting the successful records before zero padding reproduces the prescribed chronological row. Repeated candidates remain in the output. -/
namespace OwfCommit.V19TargetProofFreshRows

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofBit
open V19CircuitProofPacket (cat)
open V19RoutineProofPredicate (branch natLt)
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable
open V19HonestProofBits (width)
open V19TargetProofSchedule (Num BitCode)
open V19RecordProofCodec (cell)
open V19FairTapeMachine (append append_cells)
open V19FlowProofSpec (record)
open V19FlowProofPlan (Plan)
open V19ResponderProofData (Serves Access Slots)
open V19ResponderProofCompose (transform thenDo)
open V19ResponderProofLocal (bind constant)
open V19FreshProofPlan (steps stopped pick)
open V19GaugeProof (Run)
open V19FreshProofRead (singleCycle)
open V19RecordProofCodec (row)
open RecorderInstrument (History)
open V19CircuitProofTable (room index extended source)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {b : ℕ} {E : Type}

/-- A failed trial contributes zero symbols before padding. -/
def keep (v : Option (Bits b)) : Word :=
  if v.isSome then List.ofFn (cell v) else []

def compact (xs : List (Bits b)) : Word :=
  xs.flatMap (fun v => List.ofFn (cell (some v)))

theorem records (j : ℕ) (h : History E (Bits b) j) :
    (List.finRange j).flatMap (fun i => keep (History.record j h i).2) =
      compact (History.candidates j h) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    obtain ⟨⟨e,v⟩,h⟩ := h
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    change keep v ++ (List.finRange j).flatMap (fun i => keep (History.record j h i).2) = _
    rw [ih]
    cases v <;> rfl

theorem padded (W : ℕ) (xs : List (Bits b)) (fit : xs.length ≤ W) :
    List.ofFn (row (fun i : Fin W => xs[i.val]?)) =
      compact xs ++ List.replicate (W*(b+1) - (compact xs).length) false := by
  induction W generalizing xs with
  | zero =>
    have hx : xs = [] := by simpa using fit
    subst xs
    simp [compact]
  | succ W ih =>
    cases xs with
    | nil =>
      have hz : row (fun i : Fin (W+1) => ([] : List (Bits b))[i.val]?) = (fun _ => false) := rfl
      rw [hz]
      simp only [compact,List.flatMap_nil,List.nil_append,List.length_nil,Nat.sub_zero,List.ofFn_const]
    | cons a xs =>
      have hi := ih xs (Nat.le_of_succ_le_succ fit)
      rw [row,← V19HashProofRows.concat,List.finRange_succ,List.flatMap_cons,List.flatMap_map]
      change List.ofFn (cell (some a)) ++
        (List.finRange W).flatMap (fun i => List.ofFn (cell (xs[i.val]?))) = _
      rw [V19HashProofRows.concat,← row,hi]
      have eq : compact (a :: xs) = List.ofFn (cell (some a)) ++ compact xs := rfl
      rw [eq,List.append_assoc,List.length_append,List.length_ofFn,Nat.succ_mul, Nat.add_comm (W*(b+1)),
        Nat.add_sub_add_left]

variable {X : Type} {r n w m : X → ℕ} {u : X → Word} {v : ∀ x, Option (Bits (m x))}
    {xs : ∀ x, List (Bits (m x))}

theorem selected (h : Fits r u) (C : BitCode r u (fun x => cell (v x))) :
    Computes r u (fun x => keep (v x)) := by
  have flag := (V19TargetProofRetag.payload (y := v) h C).1
  exact byBit h flag C (literal h [])

theorem pack (h : Fits r u) (B : Num r u m) (W : Num r u w)
    (data : Computes r u (fun x => compact (xs x))) (fit : ∀ x, (xs x).length ≤ w x) :
    Computes r u (fun x => List.ofFn (row (fun i : Fin (w x) => (xs x)[i.val]?))) := by
  have count := times h W (plus h B (number h 1))
  have pad := uniformBits h (minus h count (V19HonestProofBits.len h data)) false
  apply (cat h data pad).output
  intro x
  rw [padded _ _ (fit x)]

end
end OwfCommit.V19TargetProofFreshRows
