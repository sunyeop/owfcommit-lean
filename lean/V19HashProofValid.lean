import V19HashProofEval

/-! Parse the public index and shift from the received key and evaluate the wire hash. -/
namespace OwfCommit.V19HashProofValid

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19PublicKey V19IndexedWireHash
open V19FairTapeMachine (WidthCode WidthProgram)
open V19GateStream (unary)
open V19HashProofEval TwoPhaseCommitment InteractiveHashing
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def sized {k : ℕ} (u : Word) (len : u.length = k) : Bits k :=
  fun i => u.get (Fin.cast len.symm i)

theorem of_sized {k : ℕ} (u : Word) (len : u.length = k) : List.ofFn (sized u len) = u := by
  subst k
  exact List.ofFn_get u

theorem parts {a b : ℕ} (v : Bits (a+b)) :
    List.ofFn v = List.ofFn (splitTape a b v).1 ++ List.ofFn (splitTape a b v).2 :=
  List.ofFn_add

variable {X : Type} {r n : X → ℕ} {u key data : X → Word}
    {F : NativeTargetHash.Family} {I : Index F} (C : Code I)
    (input : Fits r u) (A : Computes r u (digits n))
    (K : Computes r u key) (D : Computes r u data)

include C input A K D in
theorem valid (hk : ∀ x, (key x).length = I.wire.width (n x))
    (hd : ∀ x, (data x).length = F.width (n x)) :
    Computes r u (fun x => I.wire.target (n x) (key x) (data x)) := by
  let v := fun x => sized (key x) (hk x)
  let index := fun x => (splitTape (I.length (n x)) (F.input (n x)) (v x)).1
  let shift := fun x => (splitTape (I.length (n x)) (F.input (n x)) (v x)).2
  let d := fun x => sized (data x) (hd x)
  have splitKey (x : X) : key x = List.ofFn (index x) ++ List.ofFn (shift x) :=
    (of_sized _ (hk x)).symm.trans (parts (a := I.length (n x)) (b := F.input (n x)) (v x))
  have L := V19RoutineProofWidth.invoke C.indexWidth input A
  have idx : Computes r u (fun x => List.ofFn (index x)) := by
    apply (V19RoutineProofSlice.take input K L).output
    intro x
    rw [splitKey x]
    exact List.take_left' List.length_ofFn
  have mask : Computes r u (fun x => List.ofFn (shift x)) := by
    apply (V19RoutineProofSlice.drop input K L).output
    intro x
    rw [splitKey x]
    exact List.drop_left' List.length_ofFn
  have info : Computes r u (fun x => List.ofFn (d x)) :=
    D.output (fun x => (of_sized _ (hd x)).symm)
  apply (repeated C input A idx mask info).output
  intro x
  exact (I.wire.target_native (n x) (v x) (d x)).symm.trans
    (congrArg₂ (I.wire.target (n x)) (of_sized _ (hk x)) (of_sized _ (hd x)))

def mismatch (a b : ℕ) := (a-b)+(b-a)

include input in
theorem compareLen {w : X → Word} {m : X → ℕ} (W : Computes r u w)
    (M : Computes r u (digits m)) :
    Computes r u (digits fun x => mismatch (w x).length (m x)) := by
  have L := W.seq (V19RoutineProofLength.length (fits_of_computes W input))
  exact plus input (minus input L M) (minus input M L)

include C input A K D in
theorem evaluate :
    Computes r u (fun x => I.wire.target (n x) (key x) (data x)) := by
  let flag := fun x => mismatch (key x).length (I.wire.width (n x)) +
    mismatch (data x).length (F.width (n x))
  obtain ⟨keySize,blockSize,outSize⟩ := widths C input A
  have check : Computes r u (digits flag) :=
    plus input (compareLen input K keySize) (compareLen input D blockSize)
  have agree (x : X) : flag x = 0 ↔
      (key x).length = I.wire.width (n x) ∧ (data x).length = F.width (n x) := by
    unfold flag mismatch
    omega
  apply V19RoutineProofChoose.choose input check
  · let f := Subtype.val (p := fun x => 0 < flag x)
    apply ((uniformBits input outSize false).restrict f).output
    intro i
    have bad := mt (agree (f i)).mpr (Nat.ne_of_gt i.property)
    dsimp only [f] at bad
    simp only [V19Grid.KeyWire.target,decodeBits,f]
    split_ifs <;> first | rfl | exact False.elim (bad ⟨by assumption,by assumption⟩)
  · let f := Subtype.val (p := fun x => flag x = 0)
    exact valid C (Poly.restrict input f) (A.restrict f) (K.restrict f) (D.restrict f)
      (fun i => ((agree _).mp i.property).1) (fun i => ((agree _).mp i.property).2)

end OwfCommit.V19HashProofValid
