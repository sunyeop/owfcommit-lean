import OwfCommit.Strings.External.PositiveBase
import OwfCommit.Strings.External.ReflectBase
import OwfCommit.Strings.External.TailBase
import OwfCommit.Opening.TerminalCircuit.Cases
import OwfCommit.Strings.External.BridgeOpening

/-!
# A measured opening arm with nonnegative signed gap

Use the total opening procedure at positions below the sampled length.
The first marker tests all those positions and the current zero bit,
while keeping the preceding prefix. Two additional wires implement
the coherent comparison for the reflection.
-/
namespace OwfCommit.LengthArm

open LengthBridge (resize Response)
open LengthReflect (Implementation)
open LengthTail (Length)
open StringCommitment (Row Sender valid earlier outputs)
open TerminalCircuitArm (Arm Coord desc marked desc_position)
open ArgumentImplementationPad (position)
open CHVStartupWirePadding (pairBasis padWord)
open OpeningTerminalRail (prepareWord readWord)
open TerminalCircuitRail (accept forget)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2800

def base (p k : ℕ) (z : Coord (p+k)) : Coord p := ((pairBasis p k).symm z).1

theorem base_position (p k : ℕ) (z : Coord p) : base p k (position p k z) = z := by
  change ((pairBasis p k).symm (pairBasis p k (z,0))).1 = z
  rw [Equiv.symm_apply_apply]

theorem blank (p k : ℕ) (z : Coord p) :
    desc (position p k z) = desc z ++ List.replicate (p+k-p) false := by
  rw [desc_position,Nat.add_sub_cancel_left]

variable (P : BitProtocol) {m : ℕ → ℕ} (A : Sender m) (R : Response A)
  (W : Implementation A) (n : ℕ) {u : ℕ} (i : Fin u)
  (l : Length u i.val) (x : Row)

def arm : Arm (A.width n) :=
  let p := A.width n
  let k := W.extra n x
  let B := resize A R (fun _ => l.val)
  let j : Fin l.val := ⟨i.val,l.property.1⟩
  let data := base p k
  marked (r := 2) (position p k) (blank p k) (padWord k (A.prepare n x.1 x.2))
    (fun a => valid P B n x (data a) && !(outputs B n x (data a) j).1)
    (fun a => earlier B n x j (data a))
    (prepareWord (W.steps n x)) (readWord (W.steps n x))
    (fun a => StringCommitment.label B n x j (data (forget a))) (fun _ => True) accept

end
end OwfCommit.LengthArm
