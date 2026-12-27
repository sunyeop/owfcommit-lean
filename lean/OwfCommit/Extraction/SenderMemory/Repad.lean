import OwfCommit.Extraction.SenderMemory.Script

/-! Only one bit of each selector, and the last memory register, must
fit the retained history. All other outcomes are discarded, even if
a malformed classical query exceeds the polynomial execution budget. -/
namespace OwfCommit.SenderMemoryRepad
open MeasuredProgramPlan (eval Plan)
open MeasuredProgramLocal (action block)
open ResponseSamplerLocal (eval_bind)
open RoundSchedulePlan (pad pad_read)
open SenderMemoryScript (Row Script first copy run)
open FiniteGateSet (basis)
open Matrix
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {p v k : ℕ}

theorem one {α : Type} (W : Row p) (f : Bits W.env → α)
    (exactPost : ∀ y, f (pad W.env (pad k y)) = f y)
    (E : α → Operator (2^p)) :
    eval (action k W f) 1 [] E = ∑ y, (block W y)ᴴ * E (f y) * block W y := by
  rw [eval]
  change (∑ i : Fin (2^W.env), (CoherentSimulationPad.slice W i)ᴴ *
    E (f (pad W.env (pad k ((basis W.env).symm i)))) * CoherentSimulationPad.slice W i) = _
  rw [← Equiv.sum_comp (basis W.env)]
  simp only [Equiv.symm_apply_apply,exactPost,block]

theorem first_read {e : ℕ} (size : 1 ≤ k) (x : Bits e) :
    first (pad e (pad k x)) = first x := by
  have h : 0 < k := size
  by_cases g : 0 < e
  · simp [first,pad,h,g]
  · simp [first,pad,g]

theorem equal (S : Script p v) {K : ℕ} (small : 1 ≤ k) (large : 1 ≤ K)
    (o : p ≤ k) (O : p ≤ K) (E : Option (Bits v) → Operator (2^p)) :
    eval (run S k) 6 [] E = eval (run S K) 6 [] E := by
  unfold run
  change eval _ (1+(1+(1+(1+(1+1))))) [] _ = eval _ (1+(1+(1+(1+(1+1))))) [] _
  have post (k : ℕ) (h : p ≤ k) (a b : Bool) : ∀ y,
      S.report a b (pad p (pad k y)) = S.report a b y := by
    intro y
    rw [pad_read h]
  simp only [eval_bind,
    one (k := k) _ (fun _ => ()) (fun _ => rfl),
    one (k := K) _ (fun _ => ()) (fun _ => rfl),
    one (k := k) _ first (first_read small),
    one (k := K) _ first (first_read large),
    one (k := k) (copy p) _ (post k o _ _),
    one (k := K) (copy p) _ (post K O _ _)]

end
end OwfCommit.SenderMemoryRepad
