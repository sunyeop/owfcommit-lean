import V19TargetProofPath
import V19TargetProofPublic

/-! One finite table for the explicit compressing hash on the serialized public index and data. All loop bounds come from the three metered public widths. -/
namespace OwfCommit.V19TargetProofCode

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofTable (room lift index source extended)
open V19CircuitProofPacket (cat)
open V19LengthProofEndpoint (Instance)
open V19HonestProofBits (dot width)
open V19TargetProofLinear (MatrixKey linear affine)
open V19TargetProofProduct (Blocks Keys digest)
open TwoPhaseCommitment (splitTape)
open V19TargetProofMatrix
open V19TargetProofEncoding (capacity full)
open V19TargetProofChain (path arg at_time)
open V19TargetProofPacket (block position guesses depth column)
open V19TargetProofPacket renaming number → repetitions
open V19TargetProofWidths (numberCode blockCode guessCode depthCode outputCode capacityCode)
open V19RoutineProofWidth (invoke)
open V19TargetProofPath (Row State path_code arg_code coordinates)
open V19TargetProofPublic (base)
open V19TargetProofWidths (keyCode inputCode)
open V19PadProofInput (Input pieces inputs split_append)
open V19IndexedWireHash (Code baseQuery)
open V19TargetProofPacket (publicKey keyWidth family input)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n : X → ℕ} {u : X → Word} (L : Instance)
    {k : ∀ x, Bits (keyWidth (L.v (n x)) (n x))} {w : ∀ x, Bits (input (L.v (n x)) (n x))}

theorem key_row {j : ∀ x, Fin (guesses (L.v (n x)) (n x))}
    (h : Fits r u) (N : Num r u n) (J : Num r u (fun x => (j x).val)) (K : BitCode r u k) :
    BitCode r u (fun x => NativeTargetHash.pack (publicKey (L.v (n x)) (n x) (k x) (j x))) := by
  have D := invoke (depthCode L.program) h N
  have C := invoke (capacityCode L.program (numberCode L.program)) h N
  have M := V19HashProofRows.nth (a := fun x => guesses (L.v (n x)) (n x))
    (v := k) (i := j) h K J (times h D C)
  apply M.output
  intro x
  change List.ofFn (NativeTargetHash.pack.symm (k x) (j x)) =
    List.ofFn (NativeTargetHash.pack (NativeTargetHash.pack.symm
      (NativeTargetHash.pack.symm (k x) (j x))))
  rw [Equiv.apply_symm_apply]

theorem evaluate (h : Fits r u) (N : Num r u n) (K : BitCode r u k) (W : BitCode r u w) :
    BitCode r u (fun x => (family (L.g (n x)) (n x)).eval (k x) (w x)) := by
  let m x := block (L.v (n x)) (n x)
  let l x := depth (L.v (n x)) (n x)
  let a x := guesses (L.v (n x)) (n x)
  let arg x := splitTape (m x) (l x) (w x)
  let g := fun x (j : Fin (a x)) => path (column (L.g (n x)) (n x) j)
    (publicKey (L.v (n x)) (n x) (k x) j) (arg x) (l x)
  have A := invoke (guessCode L.program) h N
  have D := invoke (depthCode L.program) h N
  have pair := pieces (a := m) (v := w) h D W
  suffices H : Given r u a (fun x i => List.ofFn (g x i)) by
    exact (V19HashProofRows.flatten (v := g) h A H).output (fun x =>
      congrArg List.ofFn (V19TargetProofPacket.evaluate (L.g (n x)) (k x) (w x)).symm)
  let p := fun i : Range a => i.1
  have f := room h A
  have S := V19RoutineProofPair.tail f
  have I := V19CircuitProofTable.index h A
  have R := lift h A N
  have key := key_row L (n := fun i => n (p i)) (k := fun i => k (p i)) (j := fun i => i.2) f R I (S.seq (K.restrict p))
  exact path_code L (n := fun i => n (p i)) (j := fun i => i.2) (k := fun i => publicKey (L.v (n (p i))) (n (p i)) (k (p i)) i.2)
    (w := fun i => arg (p i)) f R I key (S.seq (pair.1.restrict p)) (S.seq (pair.2.restrict p))
    (lift h A D) (fun _ => le_rfl)

theorem available : Nonempty (Code (V19TargetProofPublic.index L)) := by
  let a n := keyWidth (L.v n) n
  let b n := input (L.v n) n
  let w n := a n + b n
  have C := V19TargetProofArithmetic.add (keyCode L.program) (inputCode L.program)
  obtain ⟨h,N,V⟩ := inputs (d := w) (V19HonestProofWidth.polynomial C)
  have D := invoke (inputCode L.program) h N
  let data := fun x : Input w => splitTape (a x.1) (b x.1) x.2
  obtain ⟨K,W⟩ := pieces (v := fun x : Input w => x.2) (a := fun x => a x.1) h D V
  have E := evaluate L (k := fun x => (data x).1) (w := fun x => (data x).2) h N K W
  obtain ⟨M,run⟩ := machine E (fits_of_computes E h)
  refine ⟨⟨M,keyCode L.program,inputCode L.program,outputCode L.program,?_⟩⟩
  intro n k x
  change Bits (a n) at k
  change Bits (b n) at x
  let u : Input w := ⟨n,V19FairTapeMachine.append k x⟩
  have t : data u = (k,x) := split_append k x
  obtain ⟨out,ran,val⟩ := run u
  have query : V19PadProofInput.wire u = baseQuery n k x := by
    simp only [V19PadProofInput.wire,u,V19UniformInverter.inputWord,
      V19FairTapeMachine.append_cells,baseQuery,List.append_assoc]
  rw [query] at ran
  change out.output = List.ofFn ((family (L.g n) n).eval (data u).1 (data u).2) at val
  rw [t] at val
  exact ⟨out,ran,val⟩

def code : Code (V19TargetProofPublic.index L) := Classical.choice (available L)

end
end OwfCommit.V19TargetProofCode
