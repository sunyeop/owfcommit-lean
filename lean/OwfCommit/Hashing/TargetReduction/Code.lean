import OwfCommit.Hashing.TargetReduction.Path
import OwfCommit.Hashing.TargetReduction.Public

/-! One finite table for the explicit compressing hash on the serialized public index and data. All loop bounds come from the three metered public widths. -/
namespace OwfCommit.TargetReductionCode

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
open TargetReductionPath (Row State path_code arg_code coordinates)
open TargetReductionPublic (base)
open TargetReductionWidths (keyCode inputCode)
open NormalizationInput (Input pieces inputs split_append)
open IndexedWireHash (Code baseQuery)
open TargetReductionPacket (publicKey keyWidth family input)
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
  have M := IndexedHashCircuitRows.nth (a := fun x => guesses (L.v (n x)) (n x))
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
    exact (IndexedHashCircuitRows.flatten (v := g) h A H).output (fun x =>
      congrArg List.ofFn (TargetReductionPacket.evaluate (L.g (n x)) (k x) (w x)).symm)
  let p := fun i : Range a => i.1
  have f := room h A
  have S := WordAlgorithmPair.tail f
  have I := GateArithmeticTable.index h A
  have R := lift h A N
  have key := key_row L (n := fun i => n (p i)) (k := fun i => k (p i)) (j := fun i => i.2) f R I (S.seq (K.restrict p))
  exact path_code L (n := fun i => n (p i)) (j := fun i => i.2) (k := fun i => publicKey (L.v (n (p i))) (n (p i)) (k (p i)) i.2)
    (w := fun i => arg (p i)) f R I key (S.seq (pair.1.restrict p)) (S.seq (pair.2.restrict p))
    (lift h A D) (fun _ => le_rfl)

theorem available : Nonempty (Code (TargetReductionPublic.index L)) := by
  let a n := keyWidth (L.v n) n
  let b n := input (L.v n) n
  let w n := a n + b n
  have C := TargetReductionArithmetic.add (keyCode L.program) (inputCode L.program)
  obtain ⟨h,N,V⟩ := inputs (d := w) (HonestImplementationWidth.polynomial C)
  have D := invoke (inputCode L.program) h N
  let data := fun x : Input w => splitTape (a x.1) (b x.1) x.2
  obtain ⟨K,W⟩ := pieces (v := fun x : Input w => x.2) (a := fun x => a x.1) h D V
  have E := evaluate L (k := fun x => (data x).1) (w := fun x => (data x).2) h N K W
  obtain ⟨M,run⟩ := machine E (fits_of_computes E h)
  refine ⟨⟨M,keyCode L.program,inputCode L.program,outputCode L.program,?_⟩⟩
  intro n k x
  change Bits (a n) at k
  change Bits (b n) at x
  let u : Input w := ⟨n,FairTapeMachine.append k x⟩
  have t : data u = (k,x) := split_append k x
  obtain ⟨out,ran,val⟩ := run u
  have query : NormalizationInput.wire u = baseQuery n k x := by
    simp only [NormalizationInput.wire,u,UniformInverter.inputWord,
      FairTapeMachine.append_cells,baseQuery,List.append_assoc]
  rw [query] at ran
  change out.output = List.ofFn ((family (L.g n) n).eval (data u).1 (data u).2) at val
  rw [t] at val
  exact ⟨out,ran,val⟩

def code : Code (TargetReductionPublic.index L) := Classical.choice (available L)

end
end OwfCommit.TargetReductionCode
