import V19ProbeProofLoadStage
import V19ProbeProofLoadEmit

/-! Generating the complete addressed phase word, including its clean
suffix, from a uniformly indexed or explicitly serialized address table. -/
namespace OwfCommit.V19ProbeProofLoad
open V19StackProofCode V19StackProofUnary V19RoutineProofCalc V19RoutineProofGrowth
open V19RoutineProofJoin V19RoutineProofLoop V19RoutineProofSub
open V19RoutineProofTable (Given)
open V19RoutineProofSequence (Data)
open V19RoutineProofSum (numEq)
open V19RoutineProofList (concatenate)
open V19CircuitProofTable (room index lift extended)
open V19RoutineProofPredicate (iteWord natLt branch)
open V19ProbeProofUniform (SignMachine)
open V19ProbeProofPhase (q circuit)
open V19ReadProofReverse (inverse inverse_map)
open V19GateStream (Block rawStep)
open V19DecodeProofBlock (Fields)
open V19DecodeProofList (Commands)
open V19WireProof (rename)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r d n m : X → ℕ} {u : X → Word}
    {address : ∀ x, Fin (m x) → Address (d x)}

theorem sources (input : Fits r u) (N : Computes r u (digits n)) (M : Computes r u (digits m))
    (A : Given r u m (fun x i => ones (code (address x i)))) :
    Given r u n (fun x i => ones (code (source (address x) (n x) i))) := by
  have h := room input N
  have I := index input N
  have J := lift input N M
  have B := minus h I J
  have U := V19RoutineProofPair.tail h
  have body : Computes (V19CircuitProofTable.source n r) (extended n u)
      (fun i : Range n => if e : i.2.val-m i.1 < m i.1 then
        ones (code (address i.1 ⟨i.2.val-m i.1,e⟩)) else ones 0) := by
    apply branch h (natLt h B J)
    · let p := fun i : {i : Range n // i.2.val-m i.1 < m i.1} => i.val
      let j := fun i : {i : Range n // i.2.val-m i.1 < m i.1} =>
        (⟨i.val.1,⟨i.val.2.val-m i.val.1,i.property⟩⟩ : Range m)
      have pair := V19RoutineProofPair.mk (Poly.restrict h p) (B.restrict p) (U.restrict p)
      apply (pair.seq (Computes.restrict A j)).output
      intro i
      simp only [dite_eq_left i.property,j]
    · let p := fun i : {i : Range n // ¬ i.2.val-m i.1 < m i.1} => i.val
      apply ((number h 0).restrict p).output
      intro i
      simp only [digits,dite_eq_right i.property]
  apply (iteWord h (natLt h I J) (number h 1) body).output
  intro i
  simp only [source,digits]
  split <;> first | rfl | (split <;> rfl)

def block (S : SignMachine) {d m : ℕ} (address : Fin m → Address d) : Block :=
  ⟨d+q S.machine m,stage S address,[],[]⟩

theorem uniform (S : SignMachine) (input : Fits r u) (D : Computes r u (digits d))
    (M : Computes r u (digits m)) (A : Given r u m (fun x i => ones (code (address x i)))) :
    Fields r u (fun x => block S (address x)) := by
  have F := V19ProbeProofEmit.full S.machine input M
  have Q : Computes r u (digits fun x => q S.machine (m x)) := F.qubits
  have L := load_emit (address := fun x => source (address x) (q S.machine (m x)))
    input D Q (sources (address := address) input Q M A)
  have E := plus (room input Q) (lift input Q D) (index input Q)
  have W := V19WireProofCommands.commands (fun x => suffix (d x) (q S.machine (m x)))
    (fun x => circuit S.machine (m x)) input Q (plus input D Q) E F.forward
  refine ⟨plus input D Q,?_,F.matchPhase,F.zeroPhase⟩
  change Commands r u (fun x => (stage S (address x)).map rawStep)
  simp only [stage,List.map_append,SimulatorCost.backward,inverse_map]
  exact concatenate input (concatenate input L W) (inverse input L)

theorem serialized (S : SignMachine) (input : Fits r u) (D : Computes r u (digits d))
    (A : Data r u (fun _ => ones) (fun x => List.ofFn (fun i => code (address x i)))) :
    Fields r u (fun x => block S (address x)) := by
  have M : Computes r u (digits m) :=
    numEq (V19RoutineProofSequence.count input A) (fun _ => List.length_ofFn)
  apply uniform S input D M
  have h := room input M
  let p := fun i : Range m => i.1
  let j := fun i : Range m => Fin.cast
    (List.length_ofFn (f := fun t => code (address i.1 t))).symm i.2
  have E := V19RoutineProofSequence.get (i := j) (e := fun _ => ones)
    (l := fun i : Range m => List.ofFn (fun t => code (address i.1 t)))
    h ((V19RoutineProofPair.tail h).seq (A.restrict p)) (index input M)
  exact E.output fun i => by simp [j]

end
end OwfCommit.V19ProbeProofLoad
