import OwfCommit.Machines.WordAlgorithms.Run
import OwfCommit.Machines.WordAlgorithms.Div
import OwfCommit.Protocol.HonestImplementation.Width

/-! Lower every metered width program, including conditionals and bounded counter programs. -/
namespace OwfCommit.WordAlgorithmWidth

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmRun WordAlgorithmDiv
open FairTapeMachine (WidthCode WidthProgram)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- Evaluate a width program on every domain where its recorded time is
polynomial. A conditional restricts each recursive branch to its own inputs. -/
theorem lower (W : WidthProgram) :
    ∀ {X : Type} {r n : X → ℕ} {u : X → Word}, Fits r u → Computes r u (digits n) →
      Poly r (fun x => (W.execute (n x)).2) →
      Computes r u (digits fun x => (W.execute (n x)).1) := by
  induction W with
  | counter P c k =>
    intro X r n u input A _
    exact counter P input A c k
  | input =>
    intro X r n u _ A _
    exact A
  | literal c =>
    intro X r n u input _ _
    exact number input c
  | add W V iw iv =>
    intro X r n u input A p
    exact plus input (iw input A (p.mono (by intro x; simp only [WidthProgram.execute]; omega)))
      (iv input A (p.mono (by intro x; simp only [WidthProgram.execute]; omega)))
  | mul W V iw iv =>
    intro X r n u input A p
    exact times input (iw input A (p.mono (by intro x; simp only [WidthProgram.execute]; omega)))
      (iv input A (p.mono (by intro x; simp only [WidthProgram.execute]; omega)))
  | max W V iw iv =>
    intro X r n u input A p
    exact maximum input (iw input A (p.mono (by intro x; simp only [WidthProgram.execute]; omega)))
      (iv input A (p.mono (by intro x; simp only [WidthProgram.execute]; omega)))
  | sub W V iw iv =>
    intro X r n u input A p
    exact minus input (iw input A (p.mono (by intro x; simp only [WidthProgram.execute]; omega)))
      (iv input A (p.mono (by intro x; simp only [WidthProgram.execute]; omega)))
  | ceilDiv W V iw iv =>
    intro X r n u input A p
    exact WordAlgorithmDiv.ceiling input (iw input A (p.mono (by intro x; simp only [WidthProgram.execute]; omega)))
      (iv input A (p.mono (by intro x; simp only [WidthProgram.execute]; omega)))
  | log2 W iw =>
    intro X r n u input A p
    exact WordAlgorithmDiv.log input
      (iw input A (p.mono (by intro x; simp only [WidthProgram.execute]; omega)))
  | pow7 W iw =>
    intro X r n u input A p
    have B := iw input A (p.mono (by intro x; simp only [WidthProgram.execute]; omega))
    simp only [WidthProgram.execute,WidthProgram.septenaryPower_result]
    apply septenary input B
    exact p.mono fun x => by
      simp only [WidthProgram.execute]
      have z := HonestImplementationWidth.pow7_output (W.execute (n x)).1
      rw [WidthProgram.septenaryPower_result] at z
      omega
  | ifLt W V Y N iw iv iy ino =>
    intro X r n u input A p
    let a := fun x => (W.execute (n x)).1
    let b := fun x => (V.execute (n x)).1
    have U := iw input A (p.mono (by intro x; simp only [WidthProgram.execute]; omega))
    have H := iv input A (p.mono (by intro x; simp only [WidthProgram.execute]; omega))
    apply WordAlgorithmChoose.choose input (minus input H U)
    · let f := Subtype.val (p := fun x => 0 < b x - a x)
      have e (x : {x // 0 < b x - a x}) : (W.execute (n (f x))).1 < (V.execute (n (f x))).1 :=
        by change a x.val < b x.val; have := x.property; omega
      have cost : Poly (fun x => r (f x)) (fun x => (Y.execute (n (f x))).2) := by
        apply (p.restrict f).mono
        intro x
        simp only [WidthProgram.execute,ite_eq_left (e x)]
        omega
      apply (iy (Poly.restrict input f) (A.restrict f) cost).output
      intro x
      change ones _ = ones ((WidthProgram.ifLt W V Y N).execute (n (f x))).1
      simp only [WidthProgram.execute,ite_eq_left (e x)]
    · let f := Subtype.val (p := fun x => b x - a x = 0)
      have e (x : {x // b x - a x = 0}) : ¬ (W.execute (n (f x))).1 < (V.execute (n (f x))).1 :=
        Nat.not_lt.mpr (Nat.sub_eq_zero_iff_le.mp x.property)
      have cost : Poly (fun x => r (f x)) (fun x => (N.execute (n (f x))).2) := by
        apply (p.restrict f).mono
        intro x
        simp only [WidthProgram.execute,ite_eq_right (e x)]
        omega
      apply (ino (Poly.restrict input f) (A.restrict f) cost).output
      intro x
      change ones _ = ones ((WidthProgram.ifLt W V Y N).execute (n (f x))).1
      simp only [WidthProgram.execute,ite_eq_right (e x)]

theorem invoke {w : ℕ → ℕ} (C : WidthCode w) {X : Type} {r n : X → ℕ} {u : X → Word}
    (input : Fits r u) (A : Computes r u (digits n)) :
    Computes r u (digits fun x => w (n x)) := by
  have clocks : Poly id (fun m => (C.program.execute m).2) := C.polynomial
  have budget := clocks.compose (a := n) (r := r) (size input A)
  exact (lower C.program input A budget).output fun x => congrArg ones (C.result (n x))

theorem uniform {w : ℕ → ℕ} (C : WidthCode w) :
    ∃ M : UniformWordMachine.Machine, ∀ n, Outputs M n (ones n) (ones (w n)) := by
  have input : Fits id (digits id) := fit.mpr (self _)
  have A := invoke C input (identity id (digits id))
  exact WordAlgorithmRelease.machine A (fits_of_computes A input)

end OwfCommit.WordAlgorithmWidth
