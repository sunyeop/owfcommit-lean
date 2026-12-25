import V19BridgeProofRail
import V19OpeningTerminalDecode
import V19CoherentProofPad

/-! Recover the addressed response, check the physical rail and blank workspace, and decode the branch marker. -/
namespace OwfCommit.V19BridgeProofSector

open ClassicalInteraction
open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine Result)
open V19HonestProofBits (len)
open V19RoutineProofSum (numEq)
open V19NPRowCodec (encodeNat encodeTranscript)
open V19RoundProofBinary (encoded number_of_repr)
open V19RoutineProofScan (wrap project scan)
open GraphWire (frame encodeVector)
open V19CircuitProofTable (room lift)
open V19RoutineProofSequence (serial Data)
open V19RoutineProofTrace (record)
open V19FiniteGateSet
open V19GateStream (rawStep encodeStep)
open V19DecodeProofWalk (Steps)
open V19DecodeProofList (Commands)
open V19RoutineProofList (concatenate)
open V19OpeningNativeControl (enableWire scratchWire dataWire)
open V19RoutineProofPredicate (Checks natEq natLt iteWord branch transfer)
open V19RoutineProofEqual (words)
open V19HonestProofBits (both neg)
open V19HonestProofCases (Bit)
open V19LastProofArm (Coord desc)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

open V19OpeningCommonLayout (address address_bits width flags)
open V19OpeningCommonLayoutPadding (environment)
open V19CHVStartupWirePadding (pairBasis pairBasis_apply)
open V19OpeningTerminalDecode (outcome)
open private OwfCommit.V19OpeningCommonLayout.branchFlags from V19OpeningCommonLayout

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
  simp only [desc,V19CoherentProofPad.unzero]
  exact bits input N (g := fun i => V19CoherentProofPad.zeros (n i)) (literal h [false])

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
  refine ⟨F,transfer (V19RoutineProofPredicate.and input u₁
    (V19RoutineProofPredicate.and input u₂ u₃)) ?_⟩
  intro x
  simp only [List.cons.injEq,and_true,V19LastProofArm.desc_inj.eq_iff]
  rw [Prod.ext_iff]

end
end OwfCommit.V19BridgeProofSector
