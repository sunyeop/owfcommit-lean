import V19TargetProofEncoding
import V19LengthProofEndpoint
import V19RoutineProofFold

/-! A uniform binary-matrix evaluator, and blocks of calls to the given square one-way evaluator. -/
namespace OwfCommit.V19TargetProofMatrix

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
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

abbrev BitCode {X : Type} (r : X → ℕ) (u : X → Word) {a : X → ℕ} (v : ∀ x, Bits (a x)) :=
  Computes r u (fun x => List.ofFn (v x))

abbrev Num {X : Type} (r : X → ℕ) (u : X → Word) (a : X → ℕ) := Computes r u (digits a)

variable {X : Type} {r n a b c : X → ℕ} {u : X → Word}

theorem read_row {M : ∀ x, Fin (a x) → Bits (b x)} {i : ∀ x, Fin (a x)}
    (h : Fits r u) (H : BitCode r u (fun x => NativeTargetHash.pack (M x)))
    (I : Num r u (fun x => (i x).val)) (B : Num r u b) :
    BitCode r u (fun x => M x (i x)) := by
  apply (V19HashProofRows.nth (a := a) (b := b) (i := i)
    (v := fun x => NativeTargetHash.pack (M x)) h H I B).output
  intro x
  rw [Equiv.symm_apply_apply]

theorem linear_code {M : ∀ x, MatrixKey (a x) (b x)} {w : ∀ x, Bits (a x)}
    (h : Fits r u) (B : Num r u b) (H : BitCode r u (fun x => NativeTargetHash.pack (M x)))
    (W : BitCode r u w) : BitCode r u (fun x => linear (M x) (w x)) := by
  have A := width h W
  apply V19RoutineProofTable.bits (g := fun x => linear (M x) (w x)) h B
  let p := fun i : Range b => i.1
  have f := room h B
  have old := V19RoutineProofPair.tail f
  have m := old.seq (H.restrict p)
  have s := old.seq (W.restrict p)
  have row := read_row (M := fun i => M (p i)) (i := fun i => i.2) f m
    (V19CircuitProofTable.index h B) (lift h B A)
  exact dot f row s

theorem matrix_code {M : ∀ x, MatrixKey (a x) (b x)} {t : ∀ x, Bits (b x)} {w : ∀ x, Bits (a x)}
    (h : Fits r u) (H : BitCode r u (fun x => NativeTargetHash.pack (M x)))
    (T : BitCode r u t) (W : BitCode r u w) :
    BitCode r u (fun x => affine (M x,t x) (w x)) :=
  xorWords h T (linear_code (M := M) h (width h T) H W)

variable (L : Instance)

theorem primitive {w : ∀ x, Bits (L.v (n x))} (h : Fits r u) (N : Num r u n)
    (W : BitCode r u w) : BitCode r u (fun x => L.g (n x) (w x)) := by
  have query := V19PadProofInput.packet h N W
  exact query.seq (V19RoutineProofInvoke.computes L.evaluator (fits_of_computes query h)
    (size h N) (fun x => L.total (n x) (w x)))

def keyBits {v r T : ℕ} (M : Keys v r T) :=
  NativeTargetHash.pack fun i => NativeTargetHash.pack (M i)

theorem digest_code {M : ∀ x, Keys (L.v (n x)) (a x) (b x)}
    {w : ∀ x, Blocks (L.v (n x)) (b x)} (h : Fits r u) (N : Num r u n)
    (A : Num r u a) (B : Num r u b)
    (H : BitCode r u (fun x => keyBits (M x)))
    (W : BitCode r u (fun x => NativeTargetHash.pack (w x))) :
    BitCode r u (fun x => NativeTargetHash.pack (digest (L.g (n x)) (M x) (w x))) := by
  apply V19HashProofRows.flatten (v := fun x => digest (L.g (n x)) (M x) (w x)) h B
  let p := fun i : Range b => i.1
  have f := room h B
  have old := V19RoutineProofPair.tail f
  have m := old.seq (H.restrict p)
  have s := old.seq (W.restrict p)
  have J := V19CircuitProofTable.index h B
  have nn := lift h B N
  have v := V19RoutineProofWidth.invoke L.program f nn
  have a' := lift h B A
  have row := read_row (M := fun i j => NativeTargetHash.pack (M (p i) j))
    (i := fun i => i.2) f m J (times f a' v)
  have val := read_row (M := fun i => w (p i)) (i := fun i => i.2) f s J v
  have g := primitive L f nn val
  exact linear_code (M := fun i => M (p i) i.2) f a' row g

end
end OwfCommit.V19TargetProofMatrix
