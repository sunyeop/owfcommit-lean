import OwfCommit.Circuits.RowSynthesis.Calls
import OwfCommit.Circuits.RowSynthesis.Budget
import OwfCommit.Machines.WordAlgorithms.Data

/-! Widths and bit offsets used by the uniform compilation. Each
field is a contiguous interval in the public part of the register. -/
namespace OwfCommit.RowSynthesisLayout

open StackProgramCode (Word)
open StackProgramUnary (ones)
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin
open WordAlgorithmLoop
open WordAlgorithmTable (Given)
open GateArithmeticTable (room lift index extended source)
open WordAlgorithmSum (numEq logTwo)
open HeavyParentInstrument RowSynthesisFrames RowSynthesisCoin
open RowOperatorSpec (Setup)
open VerifierInputList (Commands)
open GateStream (rawStep)
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

structure Design where
  d : ℕ
  w : ℕ
  p : ℕ
  j : ℕ
  Q : Type
  P : Bits w → Program (Option (Bool × Q)) d
  setup : Setup P p j
  c : Coin
  n : ℕ
  k : ℕ

namespace Design

variable (z : Design)

abbrev b := z.c.bits
abbrev t := total z.w z.b z.n z.k
abbrev δ := z.p+z.j+z.t+2
abbrev pad := RowSynthesisCalls.capacity z.setup z.c z.n z.k
abbrev q := z.δ+z.pad
abbrev Y := Bits (z.w+1)

end Design

variable {X : Type} {r a n : X → ℕ} {u : X → Word}

abbrev Num (r : X → ℕ) (u : X → Word) (n : X → ℕ) := Computes r u (digits n)

structure Sizes (r : X → ℕ) (u : X → Word) (z : X → Design) : Prop where
  input : Fits r u
  mem : Num r u (fun x => (z x).p)
  workspace : Num r u (fun x => (z x).j)
  reply : Num r u (fun x => (z x).setup.reply.val)
  row : Num r u (fun x => (z x).w)
  total : Num r u (fun x => (z x).c.total)
  flips : Num r u (fun x => (z x).c.flips)
  probes : Num r u (fun x => (z x).n)
  width : Num r u (fun x => (z x).k)
  grid : Num r u (fun x => 2^(z x).k)

variable {z : X → Design}

def Sender (r : X → ℕ) (u : X → Word) (z : X → Design) :=
  Commands r u (fun x => (RowOperator.word (z x).setup).map rawStep)

theorem under {v : X → Word} (input : Fits r u) (N : Num r u n) (V : Computes r u v) :
    Computes (source n r) (extended n u) (fun i => v i.1) :=
  (WordAlgorithmPair.tail (room input N)).seq (V.restrict fun i : Range n => i.1)

theorem Sizes.under (S : Sizes r u z) (N : Num r u n) :
    Sizes (source n r) (extended n u) (fun i => z i.1) :=
  ⟨room S.input N,lift S.input N S.mem,lift S.input N S.workspace,lift S.input N S.reply,
    lift S.input N S.row,lift S.input N S.total,lift S.input N S.flips,lift S.input N S.probes,
    lift S.input N S.width,lift S.input N S.grid⟩

theorem Sender.under (S : Sender r u z) (h : Fits r u) (N : Num r u n) :
    Sender (source n r) (extended n u) (fun i => z i.1) := RowSynthesisLayout.under h N S

namespace Sizes
variable (S : Sizes r u z)
include S

theorem ticket : Num r u (fun x => (z x).b) := logTwo S.input S.total
theorem label : Num r u (fun x => (z x).w+(z x).b) := plus S.input S.row S.ticket
theorem front : Num r u (fun x => (z x).p+(z x).j) := plus S.input S.mem S.workspace
theorem y : Num r u (fun x => (z x).w+1) := plus S.input S.row (number S.input 1)
theorem pastLabel : Num r u (fun x => (z x).w+(z x).b+1) := plus S.input S.label (number S.input 1)
theorem response : Num r u (fun x => resp (z x).w (z x).b (z x).n) := plus S.input S.pastLabel S.probes
theorem pastY : Num r u (fun x => (z x).w+1+(z x).w) := plus S.input S.y S.row
theorem pastRow : Num r u (fun x => (z x).w+1+(z x).w+(z x).n) := plus S.input S.pastY S.probes
theorem gridSpace : Num r u (fun x => (z x).k+1) := plus S.input S.width (number S.input 1)
theorem record : Num r u (fun x => recd (z x).w (z x).n (z x).k) := plus S.input S.pastRow S.gridSpace
theorem fields : Num r u (fun x => (z x).t) := plus S.input S.response S.record
theorem data : Num r u (fun x => (z x).δ) :=
  plus S.input (plus S.input S.front S.fields) (number S.input 2)

end Sizes

structure Offset (r : X → ℕ) (u : X → Word) (f : ∀ x, Fin (n x) ↪ Fin (a x)) : Prop where
  width : Num r u n
  base : ∃ b : X → ℕ, Num r u b ∧ ∀ x i, (f x i).val = b x + i.val

namespace Offset
variable {f : ∀ x, Fin (n x) ↪ Fin (a x)}

theorem table (input : Fits r u) (M : Offset r u f) :
    Given r u n (fun x i => ones (f x i).val) := by
  obtain ⟨b,B,eq⟩ := M.base
  have N := M.width
  exact numEq (plus (room input N) (lift input N B) (index input N))
    (g := fun i => (f i.1 i.2).val) (fun i => (eq i.1 i.2).symm)

theorem point (input : Fits r u) (M : Offset r u f) {i : ∀ x, Fin (n x)}
    (I : Num r u (fun x => (i x).val)) : Num r u (fun x => (f x (i x)).val) := by
  obtain ⟨b,B,eq⟩ := M.base
  exact numEq (plus input B I) (fun x => (eq x (i x)).symm)

end Offset

namespace Sizes
variable (S : Sizes r u z)
include S

theorem activePos :
    Offset r u (fun x => active (z x).w (z x).b (z x).n (z x).k) := by
  refine ⟨S.label,_,number S.input 0,?_⟩
  exact fun _ i => (Nat.zero_add i.val).symm

theorem rowPos :
    Offset r u (fun x => RowSynthesisFrames.row (z x).w (z x).b (z x).n (z x).k) := by
  refine ⟨S.row,_,number S.input 0,?_⟩
  exact fun _ i => (Nat.zero_add i.val).symm

theorem serialPos :
    Offset r u (fun x => serial (z x).w (z x).b (z x).n (z x).k) := by
  refine ⟨S.ticket,_,S.row,?_⟩
  exact fun _ _ => rfl

theorem selectorPos :
    Offset r u (fun x => selector (z x).w (z x).b (z x).n (z x).k) := by
  refine ⟨number S.input 1,_,S.label,?_⟩
  exact fun _ _ => rfl

theorem votesPos :
    Offset r u (fun x => votes (z x).w (z x).b (z x).n (z x).k) := by
  refine ⟨S.probes,_,S.pastLabel,?_⟩
  exact fun _ _ => rfl

theorem targetPos :
    Offset r u (fun x => target (z x).w (z x).b (z x).n (z x).k) := by
  refine ⟨S.y,_,S.response,?_⟩
  exact fun _ _ => rfl

theorem fourierPos :
    Offset r u (fun x => fourier (z x).w (z x).b (z x).n (z x).k) := by
  refine ⟨S.row,_,plus S.input S.response (number S.input 1),?_⟩
  intro x i
  change resp (z x).w (z x).b (z x).n + (i.val + 1) = _
  omega

theorem probePos :
    Offset r u (fun x => probe (z x).w (z x).b (z x).n (z x).k) := by
  refine ⟨S.row,_,plus S.input S.response S.y,?_⟩
  intro x i
  change resp (z x).w (z x).b (z x).n + ((z x).w + 1 + i.val) = _
  omega

theorem historyPos :
    Offset r u (fun x => history (z x).w (z x).b (z x).n (z x).k) := by
  refine ⟨S.probes,_,plus S.input S.response S.pastY,?_⟩
  intro x i
  change resp (z x).w (z x).b (z x).n + ((z x).w + 1 + (z x).w + i.val) = _
  omega

theorem finalGridPos :
    Offset r u (fun x => finalGrid (z x).w (z x).b (z x).n (z x).k) := by
  refine ⟨S.gridSpace,_,plus S.input S.response S.pastRow,?_⟩
  intro x i
  change resp (z x).w (z x).b (z x).n + ((z x).w + 1 + (z x).w + (z x).n + i.val) = _
  omega

theorem gridPos :
    Offset r u (fun x => (RowSynthesisField.more (z x).k 1).trans
      (finalGrid (z x).w (z x).b (z x).n (z x).k)) := by
  obtain ⟨b,B,eq⟩ := S.finalGridPos.base
  exact ⟨S.width,b,B,fun x i => eq x (Fin.castAdd 1 i)⟩

end Sizes

end
end OwfCommit.RowSynthesisLayout
