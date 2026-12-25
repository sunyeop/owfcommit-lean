import V19SourceDeviceProofPair

/-! Compile the measured share and coordinate into the terminal bit string. -/
namespace OwfCommit.V19SourceDeviceProof
open V19EndProofRow
open V19EndProofScript (Script Row Static Built)
open V19EndProofSign (Uniform)
open V19EndProofDetect (detector processor)
open V19StackProofCode V19StackProofUnary
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin
open V19RoutineProofBit (byBit)
open V19RoutineProofRelease (literal)
open V19FiniteGateSet (basis)
open V19FlowProofSpec (record)
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r p d : X → ℕ} {u : X → Word}
    (D : ∀ x, PairData (p x) (d x))
    (P : ∀ x, Row (p x)) (V : ∀ x, Bool → Row (p x))
    (input : Fits r u) (R : Computes r u (digits r)) (width : Computes r u (digits p))
    (prepare : Static r u P) (turns : ∀ b, Static r u (fun x => V x b))
    (law : ∀ x b, Rotates (active (D x) b) (V x b) b)
    (accepted : Uniform r u (fun x => (D x).accepted ∘ basis (p x)))
    (sector : Uniform r u (fun x => (D x).pick true ∘ basis (p x)))
    (phase : Uniform r u (fun x => (D x).phase ∘ basis (p x)))
include input R width prepare turns law accepted sector phase in
theorem pair_build :
    ∃ S : ∀ x, Script (p x) (p x+1),
      Built r u S ∧ ∀ x, (S x).prepare = P x ∧ PairChecks (D x) (S x) := by
  obtain ⟨A,hA,mA⟩ := detector input R width (fun x => (D x).accepted) accepted
  obtain ⟨B,hB,mB⟩ := detector input R width (fun x => (D x).pick true) sector
  obtain ⟨C,hC,mC⟩ := processor input R width (fun x => (D x).phase) phase
  refine ⟨fun x => ⟨P x,C x,A x,B x,V x,pairLabel (D x)⟩,
    ⟨width,prepare,hC,hA,hB,turns,?_⟩,
    fun x => ⟨rfl,mC x,mA x,mB x,law x,rfl⟩⟩
  intro Y s z f a b y h scale data A₀ B₀ Y₀
  have growth := size h scale
  have V₀ := plus h (data.seq ((width.restrict f).raise growth)) (number h 1)
  have ok := accepted f y h scale data Y₀
  have live := sector f y h scale data Y₀
  have tail := V19RoutineProofRelease.append B₀ Y₀ h (V19RoutineProofFlush.fits_of_computes B₀ h)
  have reply : Computes s z (fun i => record (some (Fin.cons (b i) (y i) : Bits (p (f i)+1)))) := by
    apply (V19RoutineProofRelease.append (literal h [true]) tail h
      (V19RoutineProofFlush.fits_of_computes (literal h [true]) h)).output
    intro i
    simp [record,List.ofFn_succ]
  have missing : Computes s z (fun i => record (none : Option (Bits (p (f i)+1)))) := by
    apply (V19RoutineProofBit.uniformBits h (plus h (number h 1) V₀) false).output
    intro i
    rw [List.replicate_add]
    simp [record,List.ofFn_const,List.replicate_succ]
  have yes := byBit h live missing reply
  have no := byBit h live reply missing
  apply (byBit h A₀ (byBit h ok (byBit h B₀ yes no) missing) missing).output
  intro i
  change _ = record (pairLabel (D (f i)) (a i) (b i) (y i))
  dsimp only [pairLabel,Function.comp_apply]
  rw [(D (f i)).consistent (!b i)]
  have aux {j : ℕ} (a b ok live : Bool) (w : Bits j) :
      (if a then if ok then
          if b then (if live then record (none : Option (Bits (j+1))) else
            record (some (Fin.cons b w : Bits (j+1))))
          else (if live then record (some (Fin.cons b w : Bits (j+1))) else
            record (none : Option (Bits (j+1))))
        else record (none : Option (Bits (j+1)))
      else record (none : Option (Bits (j+1)))) =
      record (if a && (ok && (live == !b)) then some (Fin.cons b w : Bits (j+1)) else none) := by
    cases a <;> cases b <;> cases ok <;> cases live <;> rfl
  exact aux (a i) (b i) ((D (f i)).accepted (basis _ (y i)))
    ((D (f i)).pick true (basis _ (y i))) (y i)

end
end OwfCommit.V19SourceDeviceProof
