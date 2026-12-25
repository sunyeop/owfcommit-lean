import V19TargetProofCompute
import V19TargetProofWidths

/-! A uniform loop computing any prefix of a compression chain. The index and state retained by the loop suffice to extract the selected call in the reduction. -/
namespace OwfCommit.V19TargetProofPath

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
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n a b t : X → ℕ} {u : X → Word}

theorem coordinates {j : ∀ x, Fin (a x*b x)} (h : Fits r u) (B : Num r u b)
    (J : Num r u (fun x => (j x).val)) :
    Num r u (fun x => (finProdFinEquiv.symm (j x)).1.val) ∧
    Num r u (fun x => (finProdFinEquiv.symm (j x)).2.val) :=
  ⟨V19RoutineProofSum.floor h J B,V19RoutineProofSum.modulo h J B⟩

abbrev Row (v n : ℕ) := Fin (depth v n) → Bits (capacity v (repetitions v n))
abbrev State (v n : ℕ) := V19TargetProofChain.Word (block v n) (depth v n)

variable (L : Instance)
  {j : ∀ x, Fin (guesses (L.v (n x)) (n x))}
  {k : ∀ x, Row (L.v (n x)) (n x)} {w : ∀ x, State (L.v (n x)) (n x)}

theorem call (h : Fits r u) (N : Num r u n) (J : Num r u (fun x => (j x).val))
    {c : ∀ x, Bits (capacity (L.v (n x)) (repetitions (L.v (n x)) (n x)))}
    {y : ∀ x, Bits (block (L.v (n x)) (n x)+1)}
    (C : BitCode r u c) (Y : BitCode r u y) :
    BitCode r u (fun x => (column (L.g (n x)) (n x) (j x)).eval (c x) (y x)) := by
  have P := invoke (numberCode L.program) h N
  have Z := invoke (blockCode L.program) h N
  have coords := coordinates (a := fun x => L.v (n x)+1) (j := j) h Z J
  exact V19TargetProofCompute.run L
    (i := fun x => (position _ _ (j x)).1) (B := fun x => (position _ _ (j x)).2)
    h N P coords.1 coords.2 C Y

theorem start {z : ∀ x, Bits (a x)} {y : X → Bool} (h : Fits r u)
    (Y : Computes r u (fun x => [y x])) (Z : BitCode r u z) :
    BitCode r u (fun x => Fin.cons (y x) (z x)) := by
  apply (cat h Y Z).output
  intro x
  simp [List.ofFn_succ]

theorem path_code (h : Fits r u) (N : Num r u n) (J : Num r u (fun x => (j x).val))
    (K : BitCode r u (fun x => NativeTargetHash.pack (k x)))
    (A : BitCode r u (fun x => (w x).1)) (B : BitCode r u (fun x => (w x).2))
    (T : Num r u t) (fit : ∀ x, t x ≤ depth (L.v (n x)) (n x)) :
    BitCode r u (fun x => path (column (L.g (n x)) (n x) (j x)) (k x) (w x) (t x)) := by
  let state := fun x i => List.ofFn (path (column (L.g (n x)) (n x) (j x)) (k x) (w x) i)
  let p := fun i : Range t => i.1
  have m := invoke (blockCode L.program) h N
  have space : Fits (source t r) (V19RoutineProofFold.state t state) :=
    (Poly.restrict (size h m) p).mono (fun _ => List.length_ofFn.le)
  apply V19RoutineProofFold.fold (f := state) h T A space
  intro f old idx curr
  let q := fun i : Range t => Fin.castLE (fit (p i)) i.2
  have nn := old.seq (N.restrict p)
  have jj := old.seq (J.restrict p)
  have b := readBit (v := fun i => (w (p i)).2) (i := q) f (old.seq (B.restrict p)) idx
  have s := start (z := fun i => path (column (L.g (n (p i))) (n (p i)) (j (p i)))
    (k (p i)) (w (p i)) i.2.val) f b curr
  have cap := invoke (capacityCode L.program (numberCode L.program)) f nn
  have key := read_row (M := fun i => k (p i)) (i := q) f (old.seq (K.restrict p)) idx cap
  have z := call L (j := fun i => j (p i)) f nn jj key s
  apply z.output
  intro i
  exact congrArg List.ofFn (at_time _ (k (p i)) (w (p i)) (q i)).symm

theorem arg_code {i : ∀ x, Fin (depth (L.v (n x)) (n x))}
    (h : Fits r u) (N : Num r u n) (J : Num r u (fun x => (j x).val))
    (K : BitCode r u (fun x => NativeTargetHash.pack (k x)))
    (A : BitCode r u (fun x => (w x).1)) (B : BitCode r u (fun x => (w x).2))
    (I : Num r u (fun x => (i x).val)) :
    BitCode r u (fun x => arg (column (L.g (n x)) (n x) (j x)) (k x) (w x) (i x)) := by
  have P := path_code L (j := j) (k := k) (w := w) h N J K A B I (fun x => (i x).isLt.le)
  exact start h (readBit (i := i) h B I) P

end
end OwfCommit.V19TargetProofPath
