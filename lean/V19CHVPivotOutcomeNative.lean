import V19CHVPivotOutcome

/-! Use exactly the registered sender's environment allocation and the
observer's original clock. A shared zero-padded bank can keep one encoder
for all original widths. -/
namespace OwfCommit.V19CHVPivotOutcomeNative

open ClassicalInteraction SimulatorCost V19FiniteGateSet V19NPRowCodec
open V19ReversibleTransducerLogic V19ReversibleTransducerIO
open V19CHVPivotOutcome V19CHVPivotOutcomeDigits V19CHVPivotController

set_option backward.isDefEq.respectTransparency false

private abbrev clock (u : V19UniformSender.Program) (n : ℕ) :=
  (V19UniformSender.observer u).fuel n

private abbrev width (u : V19UniformSender.Program) (n j : ℕ) (t : Transcript) (c : Message) :=
  V19CHVStartupRouting.workBits u n j t c

private def headBytes (u : V19UniformSender.Program) (n j : ℕ) (t : Transcript) (c : Message) : Message :=
  (V19UniformSender.operation u n (.send n j t c)).2

theorem width_bound (u : V19UniformSender.Program) (n j : ℕ) (t : Transcript) (c : Message) :
    width u n j t c ≤ u.gates.fuel n :=
  (Nat.le_add_right _ _).trans (V19UniformSender.operation_size u n (.send n j t c))

def padLabel (pad : ℕ) {e : ℕ} (a : Fin (2^e)) : Fin (2^(pad+e)) :=
  Fin.castLE (Nat.pow_le_pow_right (by decide) (Nat.le_add_left e pad)) a

/-- Padding on the high-order side leaves the measured label unchanged.
This proves the address law when a single maximum-width bank is used. -/
theorem padLabel_basis (pad e : ℕ) (a : Fin (2^e)) :
    (basis (pad+e)).symm (padLabel pad a) =
      Fin.append (fun _ : Fin pad => false) ((basis e).symm a) := by
  apply List.ofFn_injective
  rw [List.ofFn_fin_append,List.ofFn_const,environment_digits,environment_digits]
  have len : pad+e-digitWidth a.val = pad+(e-digitWidth a.val) := by
    have := width_le e a
    omega
  change List.replicate (pad+e-digitWidth a.val) false ++ digits a.val =
    List.replicate pad false ++ (List.replicate (e-digitWidth a.val) false ++ digits a.val)
  rw [len,List.replicate_add,List.append_assoc]

def registeredWord {q : ℕ} (u : V19UniformSender.Program) (n j : ℕ) (t : Transcript) (c : Message)
    (L : Layout q (width u n j t c) (2*clock u n)) :=
  observerWord L (headBytes u n j t c)

private def gateBudget (e w : ℕ) : ℕ := (2*(e+2)+(e+3)^3)*(2*w*(e+1))

private theorem gateBudget_mono (w : ℕ) {a b : ℕ} (le : a ≤ b) :
    gateBudget a w ≤ gateBudget b w := by
  unfold gateBudget
  gcongr

noncomputable section

/-- Each layout uses only the environment actually declared by that
registered send. A rejected word uses zero environment qubits. -/
theorem registered_output (P : BitProtocol) {q : ℕ} (u : V19UniformSender.Program)
    (n j : ℕ) (t : Transcript) (c : Message) (L : Layout q (width u n j t c) (2*clock u n))
    (a : Fin ((registered P u n).send j t c).outcomes)
    (x : Bits q) (basisValue : read L x = (basis (width u n j t c)).symm a) (i : Fin (2*clock u n)) :
    apply L (observerClauses (width u n j t c) (clock u n) (headBytes u n j t c)) x (L.output i) =
      xor (x (L.output i)) (inputCode (clock u n) (V19InputSizedController.queryPrefix
        (V19UniformSender.observer u) n (observerQuery u n j t c a.val)) i) :=
  observerWord_output L (headBytes u n j t c) a x basisValue i

/-- The same observer encoder works for every original width in a
maximum-width bank with zero fill on its high-order wires. -/
theorem padded_registered_output (P : BitProtocol) {q : ℕ} (u : V19UniformSender.Program)
    (n j : ℕ) (t : Transcript) (c : Message) (pad : ℕ)
    (L : Layout q (pad+width u n j t c) (2*clock u n))
    (a : Fin ((registered P u n).send j t c).outcomes)
    (x : Bits q)
    (basisValue : read L x = Fin.append (fun _ : Fin pad => false) ((basis (width u n j t c)).symm a))
    (i : Fin (2*clock u n)) :
    apply L (observerClauses (pad+width u n j t c) (clock u n) (headBytes u n j t c)) x (L.output i) =
      xor (x (L.output i)) (inputCode (clock u n) (V19InputSizedController.queryPrefix
        (V19UniformSender.observer u) n (observerQuery u n j t c a.val)) i) := by
  rw [← padLabel_basis pad (width u n j t c) a] at basisValue
  exact observerWord_output L (headBytes u n j t c) (padLabel pad a) x basisValue i

end

theorem registeredWord_bound {q : ℕ} (u : V19UniformSender.Program) (n j : ℕ) (t : Transcript) (c : Message)
    (L : Layout q (width u n j t c) (2*clock u n)) :
    (registeredWord u n j t c L).length ≤ gateBudget (u.gates.fuel n) (clock u n) :=
  (observerWord_length L (headBytes u n j t c)).trans (gateBudget_mono (clock u n) (width_bound u n j t c))

open HonestArgumentCost (Polynomial)
open private OwfCommit.V19NPUniformCosts.poly_const OwfCommit.V19NPUniformCosts.poly_add
  OwfCommit.V19NPUniformCosts.poly_mul OwfCommit.V19NPUniformCosts.poly_pow from V19NPUniformCosts

local notation "polyConst" => OwfCommit.V19NPUniformCosts.poly_const
local notation "polyAdd" => OwfCommit.V19NPUniformCosts.poly_add
local notation "polyMul" => OwfCommit.V19NPUniformCosts.poly_mul
local notation "polyPow" => OwfCommit.V19NPUniformCosts.poly_pow

theorem registeredWord_polynomial (u : V19UniformSender.Program) :
    Polynomial (fun n => gateBudget (u.gates.fuel n) (clock u n)) := by
  have G : Polynomial u.gates.fuel := ⟨u.gates.coefficient,u.gates.degree,fun _ => le_rfl⟩
  let O := V19UniformSender.observer u
  have A : Polynomial O.fuel := ⟨O.coefficient,O.degree,fun _ => le_rfl⟩
  exact polyMul (polyAdd (polyMul (polyConst 2) (polyAdd G (polyConst 2))) (polyPow (polyAdd G (polyConst 3)) 3))
    (polyMul (polyMul (polyConst 2) A) (polyAdd G (polyConst 1)))

end OwfCommit.V19CHVPivotOutcomeNative
