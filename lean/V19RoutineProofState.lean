import V19RoutineProofCounter
import V19RoutineProofVector

/-! Encode the program counter, result and all registers and recover them from the same string. -/
namespace OwfCommit.V19RoutineProofState

open V19StackProofCode V19StackProofUnary V19RoutineProofCalc V19RoutineProofGrowth
open V19RoutineProofFlush V19RoutineProofRelease V19RoutineProofJoin
open V19RoutineProofMul V19RoutineProofSub V19RoutineProofLoop V19RoutineProofPair
open V19RoutineProofCompare V19RoutineProofVector V19RoutineProofCounter
open V19FairTapeMachine (CounterProgram)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable (P : CounterProgram)
def tag : Option (Label P) → ℕ
  | none => 0
  | some i => i.val+1

theorem tag_injective : Function.Injective (tag P) := by
  intro i j
  cases i <;> cases j <;> simp [tag]
  exact Fin.ext

def encode (q : State P) := pack q.out (pack (tag P q.pc) (vector (P.registers+1) q.regs))

variable {X : Type} {r : X → ℕ} {u : X → Word} {Q : X → State P}

theorem build (input : Fits r u) (o : Computes r u (digits fun x => (Q x).out))
    (pc : Computes r u (digits fun x => tag P (Q x).pc))
    (v : ∀ j, Computes r u (digits fun x => (Q x).regs j)) :
    Computes r u (fun x => encode P (Q x)) :=
  V19RoutineProofPair.mk input o
    (V19RoutineProofPair.mk input pc (V19RoutineProofVector.assemble input v))

theorem tag_size (q : State P) : tag P q.pc ≤ P.labels+1 := by
  cases q.pc with
  | none => exact Nat.zero_le _
  | some i => exact i.isLt

theorem fits {b : X → ℕ} (p : Poly r b) (bound : ∀ x, Small P (Q x) (b x)) :
    Fits r (fun x => encode P (Q x)) :=
  V19RoutineProofPair.bounded (p.mono (fun x => (bound x).2))
    (V19RoutineProofPair.bounded ((const r (P.labels+1)).mono (fun x => tag_size P (Q x)))
      (V19RoutineProofVector.bounded (f := fun x => (Q x).regs)
        (fun j => p.mono (fun x => (bound x).1 j))))

theorem read (h : Fits r (fun x => encode P (Q x))) :
    let stream := fun x => encode P (Q x)
    Computes r stream (digits fun x => (Q x).out) ∧
    Computes r stream (digits fun x => tag P (Q x).pc) ∧
    ∀ j, Computes r stream (digits fun x => (Q x).regs j) := by
  let nums := fun x => vector (P.registers+1) (Q x).regs
  let tagged := pair (fun x => tag P (Q x).pc) nums
  have all : Fits r (pair (fun x => (Q x).out) tagged) := h
  have mid := V19RoutineProofPair.tail all
  have M : Fits r (pair (fun x => tag P (Q x).pc) nums) := fits_of_computes mid all
  have cells := mid.seq (V19RoutineProofPair.tail M)
  have good := fits_of_computes cells all
  exact ⟨V19RoutineProofPair.head all,mid.seq (V19RoutineProofPair.head M),
    fun j => cells.seq (project (f := fun x => (Q x).regs) good j)⟩

end OwfCommit.V19RoutineProofState
