import V19ProbeProofPredicate
import V19EmitProofMachine
import V19EmitProofBudget
import V19QueryProofBinary

/-! Uniform unary budgets and Boolean controls for the two probe families. -/
namespace OwfCommit.V19ProbeProofCompute
open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofPacket (cat)
open V19RoutineProofSum (logTwo numEq)
open V19RoutineProofPredicate (Checks natLt iteWord)
open V19EmitProofCoin V19EmitProofBudget V19EmitProofMark V19ProbeProofPredicate
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r q a m n w : X → ℕ} {u : X → Word}
  {c : X → Coin} {h : ∀ x, Bits (n x)}

theorem calibration (cfg : V19CHVDiscreteCut.Parameters)
    (input : Fits r u) (Q : Computes r u (digits q)) (hq : ∀ x, 0 < q x) :
    Computes r u (digits fun x => (calibrated cfg (q x) (hq x)).total) ∧
    Computes r u (digits fun x => (calibrated cfg (q x) (hq x)).flips) ∧
    Computes r u (digits fun x => V19EmitProofThreshold.numerator (calibrated cfg (q x) (hq x))) := by
  have D := times input (number input cfg.coin.den) Q
  have F := number input cfg.coin.num.natAbs
  exact ⟨D,F,minus input D (times input (number input 2) F)⟩

theorem ticketBits (input : Fits r u)
    (D : Computes r u (digits fun x => (c x).total)) :
    Computes r u (digits fun x => (c x).bits) ∧
    Computes r u (digits fun x => (c x).slots) := by
  have W := logTwo input D
  exact ⟨W,V19QueryProofBinary.power input W
    (((const r 2).mul (size input D)).mono fun x => (c x).cap)⟩

theorem budget (input : Fits r u)
    (D : Computes r u (digits fun x => (c x).total)) (A : Computes r u (digits a))
    (ha : ∀ x, 0 < a x) :
    Computes r u (digits fun x => probes (c x) (a x)) ∧
    Computes r u (digits fun x => width (c x) (a x)) ∧
    Computes r u (digits fun x => grid (c x) (a x)) := by
  have N := times input (times input (number input 4) D) (V19EmitProofMachine.square input A)
  have W := logTwo input N
  exact ⟨N,W,V19QueryProofBinary.power input W
    (((const r 2).mul (size input N)).mono fun x => grid_hi (c x) (ha x))⟩

theorem rewind (input : Fits r u) (H : Computes r u (fun x => List.ofFn (h x))) :
    Computes r u (fun x => [vote (h x) ()]) := V19EmitProofMachine.rewind input H

theorem record {z : ∀ x, Fin (m x) × Bool}
    (input : Fits r u)
    (D : Computes r u (digits fun x => (c x).total))
    (F : Computes r u (digits fun x => (c x).flips))
    (H : Computes r u (fun x => List.ofFn (h x))) (M : Computes r u (digits m))
    (I : Computes r u (digits fun x => (z x).1.val))
    (B : Computes r u (fun x => [(z x).2])) :
    Computes r u (fun x => [testSign (c x) (m x) (h x) (z x)]) := by
  have test := V19EmitProofMachine.mark input D (minus input D (times input (number input 2) F)) H M I
  apply (byBit input test (literal input [true]) B).output
  intro x
  unfold testSign V19EmitProofThreshold.numerator
  split <;> rfl

variable {y : ∀ x, Bits (w x+1)} {v : ∀ x, Bits (w x)} {b : X → Bool}

theorem twisted (input : Fits r u)
    (Y : Computes r u (fun x => List.ofFn (y x)))
    (H : Computes r u (fun x => List.ofFn (v x)))
    (B : Computes r u (fun x => [b x])) :
    Computes r u (fun x => [twist (y x) (v x) (b x)]) := by
  have U : Computes r u (fun x => List.ofFn (InteractiveHashing.cons true (v x))) := by
    apply (cat input (literal input [true]) H).output
    intro x
    simp [InteractiveHashing.cons,List.ofFn_succ]
  exact V19RoutineProofBit.xor input (V19HonestProofBits.dot input U Y) B

theorem reflected {t : ∀ x, (c x).Ticket} (input : Fits r u)
    (D : Computes r u (digits fun x => (c x).total))
    (F : Computes r u (digits fun x => (c x).flips))
    (Y : Computes r u (fun x => List.ofFn (y x)))
    (H : Computes r u (fun x => List.ofFn (v x)))
    (I : Computes r u (digits fun x => ((c x).rank (t x)).val))
    (B : Computes r u (fun x => [b x])) :
    Computes r u (fun x => [reject (c x) (y x) (v x) (t x) (b x)]) := by
  have T := twisted input Y H B
  apply (iteWord input (natLt input I D) (V19RoutineProofBit.xor input T (natLt input I F))
    (literal input [true])).output
  intro x
  rw [reject_rank]
  split <;> rfl

end OwfCommit.V19ProbeProofCompute
