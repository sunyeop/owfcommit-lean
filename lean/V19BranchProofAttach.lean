import V19BranchProofUniform
import V19BranchProofSelection
import V19TailProofUniform

/-! Reassemble the public transcript after a successful branch.
The suffix starts at the exact coordinate returned by the prefix. -/
namespace OwfCommit.V19BranchProofAttach

open ClassicalInteraction
open V19StackProofCode (Word)
open V19FlowProofPlan (Plan)
open V19ResponderProofLocal (constant bind)
open V19ResponderProofLoop (loop atTick update inside done)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open V19TailProofCode (Point point cell payload)
open V19ResponderProofOption (encode byCode)
open V19CampaignProofNode (Row History tick next extend)
open V19CampaignProofBranch (Body run)
open V19RoutineProofCalc V19RoutineProofJoin
open V19RoutineProofGrowth (Poly const)
open V19RoutineProofSub (minus)
open V19RoutineProofMul (times)
open V19RoutineProofPredicate (natEq)
open V19RoutineProofSlice (take drop joinWords)
open V19RoutineProofScan (wrap project)
open V19RoutineProofFlush (fits_of_computes)
open V19RoutineProofRelease (literal)
open V19CircuitProofPacket (cat)
open V19ResponderProofData (Access Slots Serves)
open V19ResponderProofCompose (transform)
open V19EmitProofCodec (output)

open V19ResponderProofLocal (map)
open V19TailProofTape (pack pack_append pack_cast)
open V19CHVQueryExecution (appendTail)
open InteractiveHashing (PublicTranscript)
open private OwfCommit.V19CHVQueryExecution.completeTranscript from V19CHVQueryExecution

variable {m w D k : ℕ}

def append (cut : Fin (m+1)) (h : PublicTranscript cut.val (w+(m-cut.val)))
    (z : History Point (m-cut.val) w) : History Point m w :=
  (OwfCommit.V19CHVQueryExecution.completeTranscript (Nat.sub_add_cancel (Nat.le_of_lt_succ cut.isLt))
    (appendTail (m-cut.val) w cut.val h z.1),z.2)

def suffix (cut : Fin (m+1))
    (last : Point → Plan (Option (History Point (m-cut.val) w)) D k) :
    Option (History Point cut.val (w+(m-cut.val))) → Plan (Option (History Point m w)) D k
  | none => constant none
  | some (h,q) => map (last q) (Option.map (append cut h))

theorem append_code (cut : Fin (m+1)) (h : PublicTranscript cut.val (w+(m-cut.val)))
    (z : History Point (m-cut.val) w) :
    payload (append cut h z) = GraphWire.frame (pack h ++ pack z.1) ++ point z.2 := by
  simp only [payload,append,OwfCommit.V19CHVQueryExecution.completeTranscript,pack_cast,pack_append]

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
    obtain ⟨T,Q⟩ := V19TailProofCode.split (y := z) F Z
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
  apply V19ResponderProofOption.serves (o := p) (e := fun _ => payload) input P
  · intro Y s v a z G eq Z
    obtain ⟨H,Q⟩ := V19TailProofCode.split (y := z) G.fit Z
    have A := L a (fun y => (z y).2) G Q
    simp only [eq]
    apply transform (fun y => Option.map (append (cut (a y)) (z y).1)) A
    intro Z₀ l u₀ b answer F E
    exact combine (w := fun x => w (a (b x))) (fun x => cut (a (b x)))
      (h := fun x => (z (b x)).1) (o := answer) F.fit (F.get H) E
  · intro Y s v a G eq
    simp only [eq,suffix]
    exact V19ResponderProofOption.failed G.fit

end
end
end OwfCommit.V19BranchProofAttach
