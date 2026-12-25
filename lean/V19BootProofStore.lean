import V19BootProofPacket

/-! Uniform access to the edge list and point updates to the table of
transcripts. Every unmodified table cell is preserved. -/
namespace OwfCommit.V19BootProofStore

open ClassicalInteraction HamiltonianProtocol MatrixGuess ArgumentReduction
open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofTable (room lift source extended)
open V19RoutineProofSum (numEq)
open V19CircuitProofPacket (cat)
open V19RoutineProofPredicate (Checks branch natEq natLt iteWord transfer)
open V19RoutineProofScan (wrap project prefixLen)
open V19RoutineProofTrace (record)
open V19RoutineProofSequence (Data serial)
open V19HonestProofCases (Bit byTest casesOf defaultCase)
open V19HonestProofBits (len)
open V19BootProofScript (History Script readout)
open V19ScheduleProofPlan (bytes bytes_length)
open V19DecodeProofList (Commands)
open V19DecodeProofLoad (instructions gatesOf)
open V19FiniteGateSet (basis)
open V19SharedOpeningProgram (Hardware Query Program adaptivePhysical guarded sourcePhysical)
open V19UniformSender (memory width)
open GraphWire (frame)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

open V19BootProofRow (Public vector packRows Edges whereAt)
open V19GuardProofBasic (Traces traceAt pos edge_pos pos_edge)
open V19RoutineProofSequence (total cost total_ofFn serial_size)

variable {X : Type} {r g : X → ℕ} {u : X → Word} {t : ∀ i, Commitments (g i)}
  {e : ∀ i, Edge (g i)} {s : X → Transcript} {es : ∀ i, List (Edge (g i))}

theorem empty (input : Fits r u) (H : Computes r u (digits g)) :
    Traces r u (fun i => fun _ : Edge (g i) => []) := by
  have L := V19QueryProofBinary.count input H
  exact V19RoutineProofData.vector (e := fun _ => record)
    (b := fun i (_ : Fin (entries (g i))) => []) input L (literal (room input L) [false])

theorem update (input : Fits r u) (H : Computes r u (digits g))
    (E : Computes r u (digits fun i => (pos (e i)).val))
    (T : Traces r u t) (S : V19RoutineProofHistory.History r u s) :
    Traces r u (fun i => Function.update (t i) (e i) (s i)) := by
  let n := fun i => entries (g i)
  let p := fun i : Range n => i.1
  have N := V19QueryProofBinary.count input H
  have V := room input N
  have U := V19RoutineProofPair.tail V
  have J := V19CircuitProofTable.index input N
  have B := natEq V J (U.seq (E.restrict p))
  have old := traceAt (i := fun i => i.2) (t := fun i => t (p i)) V (U.seq (T.restrict p)) J
  apply V19RoutineProofData.vector (e := fun _ => record)
    (b := fun i a => Function.update (t i) (e i) (s i) ((edgeOrder _).get a)) input N
  apply (iteWord V B (U.seq (S.restrict p)) old).output
  intro i
  dsimp only [p]
  by_cases eq : i.2.val = (pos (e i.1)).val
  · have h := Fin.ext eq
    rw [ite_eq_left eq,h,edge_pos,Function.update_self]
  · have neq : (edgeOrder _).get i.2 ≠ e i.1 := by
      intro same
      have j := congrArg pos same
      rw [pos_edge] at j
      exact eq (congrArg Fin.val j)
    rw [ite_eq_right eq,Function.update_of_ne neq]

theorem edge_count (input : Fits r u) (L : Edges r u es) :
    Computes r u (digits fun i => (es i).length) :=
  numEq (V19RoutineProofSequence.count (e := fun _ => ones)
    (l := fun i => whereAt (es i)) input L) (fun _ => List.length_map _)

theorem edge {i : ∀ x, Fin (es x).length} (input : Fits r u) (L : Edges r u es)
    (J : Computes r u (digits fun x => (i x).val)) :
    Computes r u (digits fun x => (pos ((es x).get (i x))).val) := by
  let q := fun x => (⟨(i x).val,by rw [whereAt,List.length_map]; exact (i x).isLt⟩ :
    Fin (whereAt (es x)).length)
  apply (V19RoutineProofSequence.get (i := q) (e := fun _ => ones)
    (l := fun x => whereAt (es x)) input L J).output
  intro x
  simp [whereAt,q,digits]

theorem size_eq {g : ℕ} (t : Commitments g) :
    (packRows t).length = (∑ i : Fin (entries g), cost record (t ((edgeOrder _).get i))) + 1 := by
  rw [packRows,V19BootProofRow.table,serial_size,total_ofFn]

theorem increase {g : ℕ} (t : Commitments g) (e : Edge g) (s : Transcript) :
    (packRows (Function.update t e s)).length ≤ (packRows t).length + (2 * (record s).length + 2) := by
  have h (i : Fin (entries g)) :
      cost record (Function.update t e s ((edgeOrder _).get i)) ≤
        cost record (t ((edgeOrder _).get i)) + if i = pos e then cost record s else 0 := by
    by_cases eq : i = pos e
    · subst i
      rw [edge_pos,Function.update_self,ite_eq_left rfl]
      exact Nat.le_add_left _ _
    · have ne : (edgeOrder _).get i ≠ e := by
        intro same
        exact eq ((pos_edge i).symm.trans (congrArg pos same))
      rw [Function.update_of_ne ne,ite_eq_right eq,Nat.add_zero]
  have le := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib] at le
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at le
  rw [size_eq,size_eq]
  change _ ≤ _ + 1 + cost record s
  omega

end
end OwfCommit.V19BootProofStore
