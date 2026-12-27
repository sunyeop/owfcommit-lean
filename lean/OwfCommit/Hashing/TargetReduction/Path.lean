import OwfCommit.Hashing.TargetReduction.Compute
import OwfCommit.Hashing.TargetReduction.Widths

/-! A uniform loop computing any prefix of a compression chain. The index and state retained by the loop suffice to extract the selected call in the reduction. -/
namespace OwfCommit.TargetReductionPath

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift index source extended)
open GateArithmeticPacket (cat)
open LengthPreservingHashEndpoint (Instance)
open HonestImplementationBits (dot width)
open TargetReductionLinear (MatrixKey linear affine)
open TargetReductionProduct (Blocks Keys digest)
open TwoPhaseCommitment (splitTape)
open TargetReductionMatrix
open TargetReductionEncoding (capacity full)
open TargetReductionChain (path arg at_time)
open TargetReductionPacket (block position guesses depth column)
open TargetReductionPacket renaming number → repetitions
open TargetReductionWidths (numberCode blockCode guessCode depthCode outputCode capacityCode)
open WordAlgorithmWidth (invoke)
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
  ⟨WordAlgorithmSum.floor h J B,WordAlgorithmSum.modulo h J B⟩

abbrev Row (v n : ℕ) := Fin (depth v n) → Bits (capacity v (repetitions v n))
abbrev State (v n : ℕ) := TargetReductionChain.Word (block v n) (depth v n)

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
  exact TargetReductionCompute.run L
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
  have space : Fits (source t r) (WordAlgorithmFold.state t state) :=
    (Poly.restrict (size h m) p).mono (fun _ => List.length_ofFn.le)
  apply WordAlgorithmFold.fold (f := state) h T A space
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
end OwfCommit.TargetReductionPath
