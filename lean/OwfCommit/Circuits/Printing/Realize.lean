import OwfCommit.Circuits.Printing.Aligned
import OwfCommit.Circuits.Printing.Response
import OwfCommit.Circuits.Printing.PacketJoint

/-!
# Realizing an original bounded gate loader in the fixed box

Both the accepted loader and its default branch are simulated. The
tape prefix is chosen once for the entire program. No bound on the
incoming word is imposed.
-/
namespace OwfCommit.PrintedCircuit.Static.Window

open AdaptiveSender (Input input limit)
open CircuitModel (machine Interface)
open SharedOpeningProgram (Hardware)
open FreshAncilla (Simple generated_iff)
open CircuitStandard (Width width_iff)
open CircuitInverter (sized_iff)
open WordAlgorithmCalc (Computes)
open WordAlgorithmJoin (digits)
open FiniteGateSet (basis)
open CircuitDefer (blank)

open CircuitModel (physical)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000
set_option maxRecDepth 3300

variable {q : ℕ → ℕ}

def Mode.report (f : Mode) (M : Hardware) (n d : ℕ) (w : Message) {m : ℕ} (h : Bits m) :=
  (machine M).result n ((machine M).select n d w).2 (w ++ f.raw h)

structure Box.Realizes (B : Box q) (M : Hardware) (f : Mode) : Prop where
  first : ∀ n w, B.first n w = (machine M).read n w
  later : ∀ n w, ∃ S : Simple (q n),
    ((machine M).select n (2^q n) w).1 = physical S.rawWord ∧
    Aligned S (B.call (B.clip n w)) (f.report M n (2^q n) w) (B.answer (B.clip n w))

theorem Covers.full {M : Hardware} {c k : ℕ} (H : Covers M c k)
    (n : ℕ) (b : Bool) {w : Message} (t : limit c k n ≤ w.length) (y z : Message) :
    (machine M).result n b (w ++ y) = (machine M).result n b (w ++ z) := by
  unfold Interface.result
  rw [← H.read n (w ++ y),← H.read n (w ++ z),List.take_append_of_le_length t,
    List.take_append_of_le_length t]

theorem realize (M : Hardware) (f : Mode) (Q : Width q) :
    ∃ B : Box q, B.Realizes M f := by
  obtain ⟨c,k,H⟩ := covers M
  let S (x : Input c k) := Simple.snapshot M x.n (q x.n) x.w
  let out (x : Input c k) := f.response M q x
  have sat (x : Input c k) (t : limit c k x.n ≤ x.w.length) (i j : Bits (S x).work) :
      out x i = out x j := H.full x.n _ t (f.raw i) (f.raw j)
  obtain ⟨B,first,later⟩ := publish Q S out (f.generated M Q c k) sat (machine M).read
    (Mode.early M c k)
  refine ⟨B,fun n w => (first n w).trans (H.read n w),?_⟩
  intro n w
  let x := bounded c k n w
  refine ⟨S x,?_,?_⟩
  · exact (congrArg Prod.fst (H.select n (2^q n) w).symm).trans
      (Packet.select_eq M n (q n) x.w)
  · obtain ⟨e,h,a⟩ := later n w
    refine ⟨e,h,?_⟩
    intro i
    apply (a i).trans
    let b := (basis (S x).work).symm i
    change (machine M).result n ((machine M).select n (2^q n) (w.take (limit c k n))).2
      (w.take (limit c k n) ++ f.raw b) = _
    rw [H.select,H.result]
    rfl

end
end OwfCommit.PrintedCircuit.Static.Window
