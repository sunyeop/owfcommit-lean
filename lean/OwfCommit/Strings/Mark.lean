import OwfCommit.Strings.Arm
import OwfCommit.Strings.Issue
import OwfCommit.Machines.WordAlgorithms.Gather
import OwfCommit.Arguments.Implementation.Marker
import OwfCommit.Arguments.Implementation.Fork

/-! Uniform generation of the terminal marker, message and acceptance
test. The public verifier sees the slice of the transcript for its own
session, while each sender opening uses the complete transcript. -/
namespace OwfCommit.StringCommitment

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits plus number)
open WordAlgorithmMul (times)
open WordAlgorithmHistory (History headPart tailPart)
open WordAlgorithmLoop (Range)
open GateArithmeticTable (room index extended)
open GateArithmeticPacket (cat)
open TerminalCircuitArm (Coord desc)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false

variable {m : ℕ → ℕ} {P : BitProtocol} {A : Sender m}

private theorem subrequest {X Y : Type} {r n : X → ℕ} {u c : X → Word}
    {h : X → Transcript} (Q : Request r u n h c) (s : Y → X) {w : Y → Word}
    (F : Fits (r ∘ s) w) (U : Computes (r ∘ s) w (u ∘ s)) :
    Request (r ∘ s) w (n ∘ s) (h ∘ s) (c ∘ s) :=
  ⟨F, U.seq (Q.security.restrict s), U.seq (Q.trace.restrict s), U.seq (Q.control.restrict s)⟩

/-- Compute joint validity over every position of the string. -/
private theorem valid_code (ok : Public P) (a : Uniform A) (M : Generated m)
    {X : Type} {r n : X → ℕ} {u : X → Word}
    (x : X → Row) (z : ∀ j, Coord (A.width (n j)))
    (Q : Request r u n (fun j => (x j).1) (fun j => (x j).2))
    (Z : Computes r u (fun j => desc (z j))) :
    Computes r u (fun j => [valid P A (n j) (x j) (z j)]) := by
  let h := fun j => m (n j)
  let s : Range h → X := Sigma.fst
  have count : Computes r u (digits h) := M.get Q.fit Q.security
  have H := room Q.fit count
  have U : Computes (r ∘ s) (extended h u) (u ∘ s) := WordAlgorithmPair.tail H
  have D := subrequest Q s H U
  have J := index Q.fit count
  have R := ok.rounds.get D.fit D.security
  have T : History (r ∘ s) (extended h u)
      (fun y => slot P (n (s y)) y.2.val (x (s y)).1) :=
    headPart H (tailPart H D.trace (times H J R)) R
  have O := a.opening (fun y => z (s y)) (fun y : Range h => y.2) D (U.seq (Z.restrict s)) J
  let flag := fun j (i : Fin (h j)) =>
    P.verify (n j) (slot P (n j) i.val (x j).1)
      (outputs A (n j) (x j) (z j) i).1 (outputs A (n j) (x j) (z j) i).2
  apply (WordAlgorithmGather.every (b := flag) Q.fit count
    (ok.verify H D.security T O.1 O.2)).output
  intro j
  apply congrArg (fun b => [b])
  apply Bool.eq_iff_iff.mpr
  simp [List.all_eq_true, flag, h, valid, StringOpening.verify]

/-- The tag stores precisely the output bits strictly before the selected
position. For the first position this produces the empty vector. -/
private theorem earlier_code (a : Uniform A)
    {X : Type} {r n : X → ℕ} {u : X → Word}
    (x : X → Row) (i : ∀ j, Fin (m (n j))) (z : ∀ j, Coord (A.width (n j)))
    (Q : Request r u n (fun j => (x j).1) (fun j => (x j).2))
    (I : Computes r u (digits fun j => (i j).val))
    (Z : Computes r u (fun j => desc (z j))) :
    Computes r u (fun j => List.ofFn (earlier A (n j) (x j) (i j) (z j))) := by
  let h := fun j => (i j).val
  let s : Range h → X := Sigma.fst
  have H := room Q.fit I
  have U : Computes (r ∘ s) (extended h u) (u ∘ s) := WordAlgorithmPair.tail H
  have D := subrequest Q s H U
  let k : ∀ y : Range h, Fin (m (n (s y))) :=
    fun y => ⟨y.2.val, y.2.isLt.trans (i (s y)).isLt⟩
  apply WordAlgorithmTable.bits Q.fit I (g := fun j => earlier A (n j) (x j) (i j) (z j))
  exact (a.opening (fun y => z (s y)) k D (U.seq (Z.restrict s)) (index Q.fit I)).1

theorem arm_generated (ok : Public P) (a : Uniform A) (M : Generated m)
    {X : Type} {r n : X → ℕ} {u : X → Word}
    (x : X → Row) (i : ∀ j, Fin (m (n j)))
    (Q : Request r u n (fun j => (x j).1) (fun j => (x j).2))
    (I : Computes r u (digits fun j => (i j).val)) :
    TerminalCircuitUniform.Generated (p := fun j => A.width (n j)) r u
      (fun j => arm P A (n j) (x j) (i j)) := by
  refine ⟨a.width.get Q.fit Q.security, number Q.fit 0, plus Q.fit I (number Q.fit 1),
    a.prepare Q, ArgumentImplementationFork.empty Q.fit, a.read Q, ?_, ?_, ?_⟩
  · intro Y s w z H U Z
    have D := subrequest Q s H U
    have V := valid_code ok a M (x ∘ s) z D Z
    have B := earlier_code a (x ∘ s) (fun y => i (s y)) z D (U.seq (I.restrict s)) Z
    exact ArgumentImplementationMarker.mark H V B
  · intro Y s w z H U Z
    have D := subrequest Q s H U
    have O := a.opening z (fun y => i (s y)) D Z (U.seq (I.restrict s))
    exact cat H O.1 O.2
  · intro Y s w z y H U Z B
    have D := subrequest Q s H U
    exact ArgumentImplementationMarker.accept (m := fun j => (i (s j)).val) (z := y) H B
      (a.accept z D Z)

end
end OwfCommit.StringCommitment
