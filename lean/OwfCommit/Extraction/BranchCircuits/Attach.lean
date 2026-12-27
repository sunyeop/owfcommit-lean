import OwfCommit.Extraction.BranchCircuits.Uniform
import OwfCommit.Extraction.BranchCircuits.Selection
import OwfCommit.Extraction.HonestSuffix.Uniform

/-! Reassemble the public transcript after a successful branch.
The suffix starts at the exact coordinate returned by the prefix. -/
namespace OwfCommit.BranchCircuitAttach

open ClassicalInteraction
open StackProgramCode (Word)
open MeasuredProgramPlan (Plan)
open ResponseSamplerLocal (constant bind)
open ResponseSamplerLoop (loop atTick update inside done)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open HonestSuffixCode (Point point cell payload)
open ResponseSamplerOption (encode byCode)
open RecorderConstructionNode (Row History tick next extend)
open RecorderConstructionBranch (Body run)
open WordAlgorithmCalc WordAlgorithmJoin
open WordAlgorithmGrowth (Poly const)
open WordAlgorithmSub (minus)
open WordAlgorithmMul (times)
open WordAlgorithmPredicate (natEq)
open WordAlgorithmSlice (take drop joinWords)
open WordAlgorithmScan (wrap project)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmRelease (literal)
open GateArithmeticPacket (cat)
open ResponseSamplerData (Access Slots Serves)
open ResponseSamplerCompose (transform)
open RowSynthesisCodec (output)

open ResponseSamplerLocal (map)
open HonestSuffixTape (pack pack_append pack_cast)
open CHVQueryExecution (appendTail)
open InteractiveHashing (PublicTranscript)
open private OwfCommit.CHVQueryExecution.completeTranscript from OwfCommit.Extraction.CHV.QueryExecution

variable {m w D k : ℕ}

def append (cut : Fin (m+1)) (h : PublicTranscript cut.val (w+(m-cut.val)))
    (z : History Point (m-cut.val) w) : History Point m w :=
  (OwfCommit.CHVQueryExecution.completeTranscript (Nat.sub_add_cancel (Nat.le_of_lt_succ cut.isLt))
    (appendTail (m-cut.val) w cut.val h z.1),z.2)

def suffix (cut : Fin (m+1))
    (last : Point → Plan (Option (History Point (m-cut.val) w)) D k) :
    Option (History Point cut.val (w+(m-cut.val))) → Plan (Option (History Point m w)) D k
  | none => constant none
  | some (h,q) => map (last q) (Option.map (append cut h))

theorem append_code (cut : Fin (m+1)) (h : PublicTranscript cut.val (w+(m-cut.val)))
    (z : History Point (m-cut.val) w) :
    payload (append cut h z) = GraphWire.frame (pack h ++ pack z.1) ++ point z.2 := by
  simp only [payload,append,OwfCommit.CHVQueryExecution.completeTranscript,pack_cast,pack_append]

section
variable {X : Type} {r m w D k t : X → ℕ} {u : X → Word}
    (cut : ∀ i, Fin (m i+1))
    {h : ∀ i, PublicTranscript (cut i).val (w i+(m i-(cut i).val))}
    {o : ∀ i, Option (History Point (m i-(cut i).val) (w i))}

theorem combine (input : Fits r u) (H : Computes r u (fun i => pack (h i)))
    (O : Computes r u (fun i => encode payload (o i))) :
    Computes r u (fun i => encode payload ((o i).map (append (cut i) (h i)))) := by
  apply byCode (o := o) (e := fun _ => payload) input O
  · intro Y a z eq Z
    have F := input.restrict a
    obtain ⟨T,Q⟩ := HonestSuffixCode.split (y := z) F Z
    have V := cat F (H.restrict a) T
    apply (cat F (literal F [true]) (cat F (wrap F V) Q)).output
    intro i
    rw [eq i,Option.map_some,encode,append_code]
    rfl
  · intro Y a eq
    exact (literal (input.restrict a) [false]).output (fun i => by rw [eq i]; rfl)

variable {last : ∀ i, Point → Plan (Option (History Point (m i-(cut i).val) (w i))) (D i) (k i)}
    {p : ∀ i, Option (History Point (cut i).val (w i+(m i-(cut i).val)))}

theorem serves (input : Fits r u)
    (P : Computes r u (fun x => encode payload (p x)))
    (L : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (a : Y → X) (q : Y → Point),
      Access r u s v a → Computes s v (fun y => point (q y)) →
      Serves s v (fun y => last (a y) (q y)) (fun y => t (a y)) (fun _ => encode payload)) :
    Serves r u (fun i => suffix (cut i) (last i) (p i)) t (fun _ => encode payload) := by
  apply ResponseSamplerOption.serves (o := p) (e := fun _ => payload) input P
  · intro Y s v a z G eq Z
    obtain ⟨H,Q⟩ := HonestSuffixCode.split (y := z) G.fit Z
    have A := L a (fun y => (z y).2) G Q
    simp only [eq]
    apply transform (fun y => Option.map (append (cut (a y)) (z y).1)) A
    intro Z₀ l u₀ b answer F E
    exact combine (w := fun x => w (a (b x))) (fun x => cut (a (b x)))
      (h := fun x => (z (b x)).1) (o := answer) F.fit (F.get H) E
  · intro Y s v a G eq
    simp only [eq,suffix]
    exact ResponseSamplerOption.failed G.fit

end
end
end OwfCommit.BranchCircuitAttach
