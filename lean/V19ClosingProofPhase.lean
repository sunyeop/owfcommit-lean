import V19ClosingProofLabel

/-! On verified witnesses, the sign of the prefix phase product is the
parity of the first repetitions before the selected component. -/
namespace OwfCommit.V19ClosingProof
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofSlice
open V19RoutineProofPair V19RoutineProofBit V19RoutineProofSub V19RoutineProofCompare
open V19RoutineProofRelease (literal)
open V19HonestProofBits (both neg)
open V19RoutineProofPredicate
open V19RoutineProofHistory (History tailPart)
open V19RoutineProofGather (same)
open V19HonestProofCases (Some Bit defaultCase andThen)
open V19HonestProofHeaders (Widths)
open V19HonestProofSlots (slot)
open V19HonestProofPacket (masked masked_data)
open V19FairTapeMachine (WidthCode)
open V19PublicKey V19IndexedWireHash
open HonestOpening TwoPhaseCommitment CopySetup NativeSenderOpening V19OpeningReadout
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2200
attribute [local irreducible] V19Grid.schedule

variable {X : Type} {r n : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

local notation "A" => V19Grid.schedule I.wire f
local notation "M" => (A).copies

variable (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d)


open V19NativeTrial (phaseProduct)
open V19RoutineProofFields (guess)
open V19HonestProofShares (shareAt)
open Matrix

theorem phase_product {m : ℕ} (l : List (Fin m → Bool)) (k : ℕ) :
    phaseProduct l k = XorHybrid.bitPhaseMatrix (fun j => parity ((l.map (fun g => g j)).take k)) := by
  induction l generalizing k with
  | nil =>
    simp [phaseProduct,XorHybrid.bitPhaseMatrix,parity]
  | cons b l ih =>
    cases k with
    | zero => simp [phaseProduct,XorHybrid.bitPhaseMatrix,parity]
    | succ k =>
      rw [phaseProduct,ih,XorHybrid.bitPhaseMatrix,XorHybrid.bitPhaseMatrix,
        XorHybrid.bitPhaseMatrix,Matrix.diagonal_mul_diagonal]
      apply congrArg Matrix.diagonal
      funext j
      change (if parity ((l.map (fun g => g j)).take k) then (-1 : ℂ) else 1) *
        (if b j then -1 else 1) =
          if (b j).xor (parity ((l.map (fun g => g j)).take k)) then -1 else 1
      cases b j <;> cases parity ((l.map (fun g => g j)).take k) <;> simp

section Words
variable {A₀ : Schedule} {R : PublicStop.Rule} {m : ℕ} {i : Fin (A₀.copies.count m)}
    {test : OpeningTest} (D : Row A₀ R m i test) (j : Fin test.dim)
local notation "L" => A₀.copies.honestOpening.shareLabels test m
local notation "C₀" => A₀.copies

theorem verified_shares (ok : D.accepted j = true) :
    (L).map (fun g => g j) = List.ofFn (shareAt C₀ m (guess ((C₀).count m) (test.witness j))) := by
  let reads (k : Fin (if (C₀).normal m then (C₀).componentsPred m+1 else 1)) (q : Fin test.dim) :=
    (((C₀).decode m (test.transcript q) (test.witness q)).map
      (fun data => data.shareVector k)).getD false
  change (List.ofFn reads).map (fun g => g j) = _
  have mode : (C₀).normal m = true := D.normal
  rw [List.map_ofFn]
  apply List.ext_getElem
  · simp only [List.length_ofFn,mode,ite_true]
  intro k left right
  have small : k < (C₀).componentsPred m + 1 := by simpa only [List.length_ofFn] using right
  let r₀ : Fin ((C₀).componentsPred m+1) := ⟨k,small⟩
  let z := ((C₀).pair m).symm (r₀,0)
  have raw := (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨word,copy,hw,decoded,_,share,_⟩ := (C₀).verified_copy_share m
    D.normal D.transcript (test.bit j) (test.witness j) raw z
  have bit : copy.bit = V19HonestProofPeek.single word :=
    (V19HonestProofSlots.sound A₀ m z _ _ _ decoded).1
  have index : ((C₀).pair m z).1.val = k := by simp [z,r₀]
  rw [index] at share
  have bound : k < (if (C₀).normal m then (C₀).componentsPred m+1 else 1) := by
    rw [mode]; exact small
  rw [List.getElem_ofFn,List.getElem_ofFn]
  change reads ⟨k,bound⟩ j = V19HonestProofPeek.single (guess ((C₀).count m) (test.witness j) z)
  rw [guess_eq hw]
  unfold reads
  rw [D.transcript_eq j]
  cases hd : (C₀).decode m D.transcript (test.witness j) with
  | none => simp [hd] at share
  | some data =>
    simp only [hd,Option.bind_some,List.getElem?_ofFn,dite_eq_left bound] at share
    exact (Option.some.inj share).trans bit

def phaseBit : Bool := D.accepted j &&
  parity (((L).map (fun g => g j)).take D.shareIndex.val)

theorem phase_on_verified (ok : D.accepted j = true) :
    phaseProduct L D.shareIndex.val j j = if phaseBit D j then -1 else 1 := by
  rw [phase_product,XorHybrid.bitPhaseMatrix,Matrix.diagonal_apply_eq]
  simp only [phaseBit,ok,Bool.true_and]

theorem phase_selected :
    phaseProduct L D.shareIndex.val * EdgeDephasing.selectionProjector D.accepted =
      XorHybrid.bitPhaseMatrix (phaseBit D) * EdgeDephasing.selectionProjector D.accepted := by
  rw [phase_product,XorHybrid.bitPhaseMatrix,XorHybrid.bitPhaseMatrix,
    EdgeDephasing.selectionProjector,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext k
  cases h : D.accepted k <;> simp [phaseBit,h]

end Words

variable {R : PublicStop.Rule} {i : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x))}
    {test : X → OpeningTest} (D : ∀ x, Row (V19Grid.schedule I.wire f) R (n x) (i x) (test x))
    (j : ∀ x, Fin (test x).dim)

variable (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val))
    (T : History r u (fun x => (D x).transcript))
    (B : Bit r u (fun x => (test x).bit (j x)))
    (V : Computes r u (fun x => (test x).witness (j x)))

private theorem parity_word {w : X → Word} (h : Fits r u) (U : Computes r u w) :
    Bit r u (fun x => parity (w x)) := by
  have W₀ : Computes r u (fun x => List.ofFn (w x).get) :=
    U.output (fun x => (List.ofFn_get (w x)).symm)
  apply (V19HonestProofBits.parityBits (y := fun x => (w x).get) h W₀).output
  intro x
  simp only [List.ofFn_get]

include C W input N J V in
theorem phase (accepted : Bit r u (fun x => (D x).accepted (j x))) :
    Bit r u (fun x => phaseBit (D x) (j x)) := by
  have cal := V19HonestProofPrograms.build f C W input N
  have G := plus input cal.components (number input 1)
  have shares := V19HonestProofSlots.shares M (n := n) input V cal.repetitions G
  have pos := V19HonestProofSlots.position M (j := i) input cal.repetitions J
  apply (both input accepted (parity_word input (take input shares pos))).output
  intro x
  dsimp only [phaseBit]
  cases ok : (D x).accepted (j x) with
  | false => rfl
  | true => rw [verified_shares (D x) (j x) ok]; rfl

end
end OwfCommit.V19ClosingProof
