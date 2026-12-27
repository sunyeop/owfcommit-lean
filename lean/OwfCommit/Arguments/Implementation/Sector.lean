import OwfCommit.Arguments.Implementation.Rail
import OwfCommit.Opening.OpeningTerminalDecode
import OwfCommit.Simulation.Coherent.Pad

/-! Recover the addressed response, check the physical rail and blank workspace, and decode the branch marker. -/
namespace OwfCommit.ArgumentImplementationSector

open ClassicalInteraction
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine Result)
open HonestImplementationBits (len)
open WordAlgorithmSum (numEq)
open NPRowCodec (encodeNat encodeTranscript)
open RoundInputCodeBinary (encoded number_of_repr)
open WordAlgorithmScan (wrap project scan)
open GraphWire (frame encodeVector)
open GateArithmeticTable (room lift)
open WordAlgorithmSequence (serial Data)
open WordAlgorithmTrace (record)
open FiniteGateSet
open GateStream (rawStep encodeStep)
open VerifierInputWalk (Steps)
open VerifierInputList (Commands)
open WordAlgorithmList (concatenate)
open OpeningNativeControl (enableWire scratchWire dataWire)
open WordAlgorithmPredicate (Checks natEq natLt iteWord branch transfer)
open WordAlgorithmEqual (words)
open HonestImplementationBits (both neg)
open HonestImplementationCases (Bit)
open TerminalCircuitArm (Coord desc)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

open OpeningCommonLayout (address address_bits width flags)
open OpeningCommonLayoutPadding (environment)
open CHVStartupWirePadding (pairBasis pairBasis_apply)
open OpeningTerminalDecode (outcome)
open private OwfCommit.OpeningCommonLayout.branchFlags from OwfCommit.Opening.OpeningCommonLayout

theorem cast_desc {n m : ℕ} (eq : n = m) (i : Coord n) :
    desc (q := m) (finCongr (congrArg (2^·) eq) i) = desc i := by
  subst m
  rfl

theorem suffix {d e : ℕ} (fit : d ≤ e) (i : Coord d) (j : Coord (e-d)) :
    desc (environment fit (i,j)) = desc i ++ desc j := by
  change desc (q := e) (finCongr (congrArg (2^·) (Nat.add_sub_of_le fit))
    (pairBasis d (e-d) (i,j))) = _
  rw [cast_desc (Nat.add_sub_of_le fit)]
  simp only [desc,pairBasis_apply,Equiv.symm_apply_apply,List.ofFn_fin_append]

theorem split {p d e : ℕ} (fit : d ≤ e) (i : Coord (width p e)) :
    let z := (address p e).symm i
    let h := (environment fit).symm z.1.2
    desc i = desc z.1.1.1 ++ (desc (q := 1) z.1.1.2 ++
      (desc h.1 ++ (desc h.2 ++ [z.2.1,z.2.2]))) := by
  obtain ⟨⟨⟨⟨a,r⟩,s⟩,u,v⟩,rfl⟩ := (address p e).surjective i
  obtain ⟨⟨i,j⟩,rfl⟩ := (environment fit).surjective s
  simp only [Equiv.symm_apply_apply]
  have h : List.ofFn (flags (u,v)) = [u,v] := by simp [List.ofFn_succ,flags]
  have k := suffix fit i j
  unfold desc at k ⊢
  rw [address_bits]
  simp only [pairBasis_apply,Equiv.symm_apply_apply,List.ofFn_fin_append,k,h,List.append_assoc]

variable {X : Type} {r n p d e : X → ℕ} {u v w : X → Word}

theorem separate (input : Fits r u) (N : Computes r u (digits n))
    (U : Computes r u (fun i => v i ++ w i)) (eq : ∀ i, (v i).length = n i) :
    Computes r u v ∧ Computes r u w := by
  constructor
  · apply (take input U N).output
    intro i
    rw [← eq, List.take_left]
  · apply (drop input U N).output
    intro i
    rw [← eq, List.drop_left]

theorem zero_desc (input : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (fun x => desc (q := n x) 0) := by
  have h := room input N
  simp only [desc,CoherentSimulationPad.unzero]
  exact bits input N (g := fun i => CoherentSimulationPad.zeros (n i)) (literal h [false])

theorem physical {i : ∀ x, Coord (width (p x) (e x))} (fit : ∀ x, d x ≤ e x)
    (b : Bool) (input : Fits r u) (P : Computes r u (digits p)) (D : Computes r u (digits d))
    (E : Computes r u (digits e)) (U : Computes r u (fun x => desc (i x))) :
    let z := fun x => (address (p x) (e x)).symm (i x)
    let h := fun x => (environment (fit x)).symm (z x).1.2
    Computes r u (fun x => desc (h x).1) ∧
      Checks r u (fun x => (z x).2 = (!b,b) ∧ (z x).1.1.2 = 0 ∧ (h x).2 = 0) := by
  have R := U.output (fun x => split (fit x) (i x))
  have A := (separate input P R (fun _ => List.length_ofFn)).2
  obtain ⟨B,C⟩ := separate input (number input 1) A (fun _ => List.length_ofFn)
  obtain ⟨F,G⟩ := separate input D C (fun _ => List.length_ofFn)
  have K := minus input E D
  obtain ⟨H,L⟩ := separate input K G (fun _ => List.length_ofFn)
  have u₁ := words input L (literal input [!b,b])
  have u₂ := words input B (zero_desc input (number input 1))
  have u₃ := words input H (zero_desc input K)
  refine ⟨F,transfer (WordAlgorithmPredicate.and input u₁
    (WordAlgorithmPredicate.and input u₂ u₃)) ?_⟩
  intro x
  simp only [List.cons.injEq,and_true,TerminalCircuitArm.desc_inj.eq_iff]
  rw [Prod.ext_iff]

end
end OwfCommit.ArgumentImplementationSector
