import OwfCommit.Recording.ResponseSampler.Fingerprint
import OwfCommit.Protocol.HonestImplementation.Recorded
import OwfCommit.Machines.WordAlgorithms.Gather

/-! Check all source rows and recover both coordinates of a successful input. -/
namespace OwfCommit.ResponseSamplerCell

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticPacket (cat)
open HonestImplementationBits (len width)
open MeasuredProgramPlan (Plan Bounded)
open RoundSchedulePlan (bytes)
open VerifierInputList (Commands)
open VerifierInputLoad (gatesOf)
open WordAlgorithmPredicate (branch natLt)
open WordAlgorithmSum (numEq)
open GateArithmeticTable (source room)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open ResponseSamplerLabel (Reading Seed code read)
open ResponseSamplerFingerprint (yes no)
open FiniteGateSet (basis)
open FairTapeMachine (WidthCode)
open PublicHashKey (Index)
open LengthNormalization (Secure)
open TargetReductionSchedule (Num)
open WordAlgorithmHistory (History)
open WordAlgorithmPredicate (natEq transfer)
open HonestImplementationBits (both)
open InteractiveHashing (decodeBits)
open HonestImplementationClassical (evaluate)
open UniformInverter (ClassicalCode)
open GateArithmeticTable (extended lift)
open WordAlgorithmGather (every)

variable {X : Type} {r n : X → ℕ} {u : X → Word} {a : X → Word × Word}

abbrev Value (n : ℕ) := Fin (ProtectedMiss.indicesAt n) × Bits n

def decode (n : ℕ) (p : Word × Word) : Option (Value n) :=
  (decodeBits (ThresholdParameters.output n 0) p.1).bind fun z =>
    (decodeBits n (p.2.take n)).map fun x => (PermutationDecoder.binary _ z,x)

theorem test (input : Fits r u) (N : Num r u n)
    (U : Computes r u (fun x => (a x).1)) (V : Computes r u (fun x => (a x).2)) :
    Computes r u (fun x => [(decode (n x) (a x)).isSome]) := by
  have T := HonestImplementationCompute.out input N (number input 0)
  apply (both input (natEq input (len input U) T)
    (natEq input (len input (take input V N)) N)).output
  intro x
  unfold decode decodeBits
  split_ifs <;> simp_all

theorem fields {p : Word × Word} {m : ℕ} {x : Value m} (ok : decode m p = some x) :
    p.1 = List.ofFn ((basis (ThresholdParameters.output m 0)).symm x.1) ∧
    p.2.take m = List.ofFn x.2 := by
  unfold decode at ok
  obtain ⟨i,hi,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [show (basis (ThresholdParameters.output m 0)) =
      PermutationDecoder.binary _ from NPFastBinary.binary_eq _]
  simp only [Equiv.symm_apply_apply]
  exact ⟨TwoPhaseCommitment.CopySetup.decodeBits_word hi,TwoPhaseCommitment.CopySetup.decodeBits_word hv⟩

theorem data {v : ∀ x, Value (n x)} (input : Fits r u) (N : Num r u n)
    (U : Computes r u (fun x => (a x).1)) (V : Computes r u (fun x => (a x).2))
    (ok : ∀ x, decode (n x) (a x) = some (v x)) :
    Computes r u (fun x => List.ofFn ((basis (ThresholdParameters.output (n x) 0)).symm (v x).1)) ∧
    Computes r u (fun x => List.ofFn (v x).2) :=
  ⟨U.output (fun x => (fields (ok x)).1),
    (take input V N).output (fun x => (fields (ok x)).2)⟩

variable {d : ℕ → ℕ} {f : FunctionFamily d}

theorem image (hf : Secure f) (W : WidthCode d) (input : Fits r u) (N : Num r u n)
    {v : ∀ x, Bits (n x)} (V : Computes r u (fun x => List.ofFn (v x))) :
    Computes r u (fun x => List.ofFn (f (n x) (v x))) := by
  obtain ⟨C,agree⟩ := hf.computable
  change ClassicalCode d at C
  change C.eval = f at agree
  rw [← agree]
  exact evaluate C input V (WordAlgorithmWidth.invoke W input N)

variable {m : X → ℕ} {t : X → Transcript}

def entry (n m : ℕ) (t : Transcript) (len : t.length = m) (i : Fin m) :=
  decode n (t.get (Fin.cast len.symm i))

theorem check (len : ∀ x, (t x).length = m x) (input : Fits r u)
    (N : Num r u n) (M : Num r u m) (T : History r u t) :
    Computes r u (fun x => [decide (∀ i, (entry (n x) (m x) (t x) (len x) i).isSome = true)]) := by
  let p := fun i : Range m => i.1
  have fit := room input M
  have G : History (source m r) (extended m u) (fun i => t (p i)) :=
    (WordAlgorithmPair.tail fit).seq (T.restrict p)
  let l := fun i : Range m => Fin.cast (len (p i)).symm i.2
  obtain ⟨U,V⟩ := WordAlgorithmHistory.read (i := l) fit G (GateArithmeticTable.index input M)
  have H := test (a := fun i => (t (p i)).get (l i)) fit (lift input M N) U V
  apply (every input M (b := fun x i => (entry (n x) (m x) (t x) (len x) i).isSome) H).output
  intro x
  apply congrArg (fun b => [b])
  apply Bool.eq_iff_iff.mpr
  simp [List.all_eq_true,List.mem_ofFn]

end
end OwfCommit.ResponseSamplerCell
