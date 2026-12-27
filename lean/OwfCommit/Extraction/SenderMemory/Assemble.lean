import OwfCommit.Extraction.SenderMemory.Row

/-! Uniform description of the six calls, given the computations on
single basis strings and the physical sender words. -/
namespace OwfCommit.SenderMemoryAssemble
open SenderMemoryRow
open SenderMemoryScript (Script Row Static Built)
open SenderMemorySign (Uniform)
open SenderMemoryDetect (detector processor)
open StackProgramCode StackProgramUnary
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin
open WordAlgorithmBit (byBit)
open WordAlgorithmRelease (literal)
open FiniteGateSet (basis)
open MeasuredProgramSpec (record)
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r p v d : X → ℕ} {u : X → Word}
    (D : ∀ x, Data (p x) (v x) (d x))
    (P : ∀ x, Row (p x)) (V : ∀ x, Bool → Row (p x))
    (input : Fits r u) (R : Computes r u (digits r)) (width : Computes r u (digits p))
    (payload : Computes r u (digits v))
    (prepare : Static r u P) (turns : ∀ b, Static r u (fun x => V x b))
    (law : ∀ x b, Rotates (D x) (V x b) b)
    (target : Computes r u (fun x => [(D x).target]))
    (accepted : Uniform r u (fun x => (D x).accepted ∘ basis (p x)))
    (sector : Uniform r u (fun x => (D x).pick true ∘ basis (p x)))
    (phase : Uniform r u (fun x => (D x).phase ∘ basis (p x)))
    (answer : CircuitReadoutCodeBlock.Uniform r u (fun x => (D x).answer ∘ basis (p x)))

include input R width payload prepare turns law target accepted sector phase answer in
theorem build :
    ∃ S : ∀ x, Script (p x) (v x),
      Built r u S ∧ ∀ x, (S x).prepare = P x ∧ Checks (D x) (S x) := by
  obtain ⟨A,hA,mA⟩ := detector input R width (fun x => (D x).accepted) accepted
  obtain ⟨B,hB,mB⟩ := detector input R width (fun x => (D x).pick true) sector
  obtain ⟨C,hC,mC⟩ := processor input R width (fun x => (D x).phase) phase
  refine ⟨fun x => ⟨P x,C x,A x,B x,V x,report (D x)⟩,
    ⟨width,prepare,hC,hA,hB,turns,?_⟩,
    fun x => ⟨rfl,mC x,mA x,mB x,law x,rfl⟩⟩
  intro Y s z f a b y h scale data A₀ B₀ Y₀
  have growth := size h scale
  have value := data.seq ((target.restrict f).raise growth)
  have V₀ := data.seq ((payload.restrict f).raise growth)
  have ok := accepted f y h scale data Y₀
  have live := sector f y h scale data Y₀
  have reply := answer f y h scale data Y₀
  have missing : Computes s z (fun i => record (none : Option (Bits (v (f i))))) := by
    apply (WordAlgorithmBit.uniformBits h (plus h (number h 1) V₀) false).output
    intro i
    simp [record,List.ofFn_const,List.replicate_add]
  have yes := byBit h value (byBit h ok (byBit h live missing reply) missing) reply
  have no := byBit h value reply (byBit h ok (byBit h live reply missing) missing)
  apply (byBit h A₀ (byBit h B₀ yes no) missing).output
  intro i
  change _ = record (report (D (f i)) (a i) (b i) (y i))
  dsimp only [report,Function.comp_apply,record]
  rw [(D (f i)).consistent (!b i)]
  have aux {w : ℕ} (a b t ok live : Bool) (answer : Option (Bits w)) :
      (if a then
        if b then
          if t then (if ok then (if live then record (none : Option (Bits w)) else record answer)
            else record (none : Option (Bits w))) else record answer
        else if t then record answer else
          if ok then (if live then record answer else record (none : Option (Bits w))) else record (none : Option (Bits w))
      else record (none : Option (Bits w))) =
        record (if a && (if b = t then ok && (live == !b) else true) then answer else none) := by
    cases a <;> cases b <;> cases t <;> cases ok <;> cases live <;> rfl
  exact aux (a i) (b i) (D (f i)).target ((D (f i)).accepted (basis _ (y i)))
    ((D (f i)).pick true (basis _ (y i))) ((D (f i)).answer (basis _ (y i)))
end
end OwfCommit.SenderMemoryAssemble
