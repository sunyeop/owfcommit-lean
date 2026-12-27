import OwfCommit.Strings.External.SignalBinding
import OwfCommit.Strings.External.Circuit

/-!
# Exact public-input games on Frontier circuits

One reduction handles all possible first inputs below its envelope.
The additional uniform draw costs a factor of the padded alphabet size.
-/
namespace OwfCommit.PublicLength.Circuit

open WordAlgorithmGrowth (Poly)
open FrontierCircuit (Device)
open CircuitModel (Network)
open CircuitStringCommitment (Sender install uniform_install compile_install)
open FrontierCircuit.Strings (Uniform Generated uniform_iff)
open StringCommitment (Public indexWidth)
open scoped ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 3200

variable {P : BitProtocol} {m U g : ℕ → ℕ}

/-- The machine and circuit definitions of binding agree for the same
session count and the same initial unary input. -/
theorem binding_iff (P : BitProtocol) (m g : ℕ → ℕ) :
    Binding P m g ↔ PublicLength.Binding P m g := by
  constructor
  · intro h A a
    have u := (uniform_iff (install A)).mpr (uniform_install a).nand
    have b := h (install A) u
    have e (n : ℕ) : gap P n (g n) (install A) = PublicLength.gap P A n (g n) := by
      rw [(compile_preserves_law_and_gap P n (g n) (install A) u).2,compile_install]
    simp only [e] at b
    exact b
  · intro h A a
    have e (n : ℕ) := (compile_preserves_law_and_gap P n (g n) A a).2
    simp only [e]
    exact h A.compile ((uniform_iff A).mp a).uniform.compile

/-- One bit circuit has nonnegative gap and bounds the squared string gap
for all `s ≤ U n` whenever the scheduled count `m n` also fits under `U n`. -/
theorem exists_bit_device_for_all_inputs (ok : Public P) (M : Generated U) (A : Sender m) (a : Uniform A) :
    ∃ B : Device, ∀ n, 0 ≤ (Device.execution.openingTest P B n).signedGap P n ∧
      (m n ≤ U n → ∀ s ≤ U n, (gap P n s A)^2 ≤
        2 * (U n : ℝ) * (2^indexWidth (U n) : ℝ)^3 *
          (Device.execution.openingTest P B n).signedGap P n) := by
  have old := ((uniform_iff A).mp a).uniform.compile
  obtain ⟨R,T,e,_,h⟩ := PublicLength.exists_bit_sender_for_all_inputs ok
    (FrontierCircuit.Strings.generated_iff.mp M) A.compile old
  let N := Network.ofHardware T
  refine ⟨Device.ofNetwork N,fun n => ?_⟩
  have same : Device.execution.openingTest P (Device.ofNetwork N) n =
      FixedExecution.execution.openingTest P T n :=
    ((Device.ofNetwork N).opening_eq (Device.realize N) P n).trans
      (Network.raise P T n (fun _ => true))
  rw [same]
  refine ⟨(h n).1,fun le s hs => ?_⟩
  rw [(compile_preserves_law_and_gap P n s A a).2,resize_gap P A.compile n s R e old]
  exact (h n).2 s hs (m n) le

theorem binding (ok : Public P) (single : CollapseBinding Device.execution P)
    (p : Poly id m) (q : Poly id g) : Binding P m g := by
  obtain ⟨U,M,cap,input⟩ := exists_common_generated_bound p q
  intro A a
  obtain ⟨B,h⟩ := exists_bit_device_for_all_inputs ok (FrontierCircuit.Strings.generated_iff.mpr M) A a
  exact negligible (StringCommitment.length_poly M) (fun n => gap P n (g n) A)
    (fun n => (Device.execution.openingTest P B n).signedGap P n)
    (fun n => (h n).2 (cap n) (g n) (input n)) (single B)

theorem public_length (ok : Public P) (single : CollapseBinding Device.execution P)
    (p : Poly id m) : Binding P m m :=
  binding ok single p p

/-- For a fixed sender and count schedule, a single negligible bound
holds for all initial inputs up to `U n`. -/
theorem exists_uniform_gap_bound (ok : Public P) (single : CollapseBinding Device.execution P)
    (p : Poly id m) (q : Poly id U) (A : Sender m) (a : Uniform A) :
    LengthBridge.Envelope U (fun n s => ENNReal.ofReal |gap P n s A|) :=
  LengthBridge.envelope_iff_schedules.mpr fun _ le =>
    binding ok single p (q.mono le) A a

end
end OwfCommit.PublicLength.Circuit
