import OwfCommit.Binding.NativeDisclosures
import OwfCommit.Binding.SecondPhase.SecondWireRows
import OwfCommit.Trees.RecursiveTape

/-! The complete weighted first checkpoint as a function of the first job
tree, before the residual private inputs or fresh second seeds are sampled. -/
namespace OwfCommit.EarlyDisclosure
open NativeHonestTree ThresholdParameters ClassicalInteraction SharedHiding TwoPhaseCommitment TwoPhaseReplay
open InteractiveHashing HonestOpening NativePhaseHiding NativeDisclosures
open scoped Classical BigOperators
noncomputable section
variable {D : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily D)
  {n : ℕ} (h : output n 0 < n) (A : TreeThresholds (f n) (depth n))
  {messages : Finset Message} (Q : ReplyPolicy messages)

abbrev S := (ProtocolGrid.schedule K f).setup n
abbrev T := RootReplay.selectedCode K f h A
abbrev N := (ProtocolGrid.schedule K f).inputPred n + 1
abbrev Early := PrefixHiding.FirstPath messages ((ProtocolGrid.schedule K f).firstRounds n)
abbrev sourceCode := pad (m := n) (inputWidth n (D n))
abbrev imageCode := pad (m := D n) (inputWidth n (D n))

def offeredOnTree (tree : NativeHonestTree.Tree) (σ pad₁ : Bits (N K f (n := n)))
    (a : Early K f (n := n) (messages := messages)) : Transcript × ℝ :=
  let first := weightedPrefix Q (send tree.firstOrder) ((ProtocolGrid.schedule K f).firstRounds n) [] a.1
  let key := a.2.1
  let br := a.2.2.1
  let ack := a.2.2.2
  let idx := ((tree.completedRoot tree.firstOrder first.1).bind (fun r => decodeBits _ r.index)).getD pad₁
  let mask := List.ofFn (maskString idx σ)
  let p₁ := first.1 ++ [(mask,key.val)]
  let hash := hashWire (S K f) σ key.val
  let p₂ := p₁ ++ [(hash,br.val)]
  let word := (((completion tree.firstOrder first.1).bind (fun log => firstOpeningOnTree log tree)).map TreeOpeningCodec.firstEncode).getD []
  let opening := List.ofFn σ ++ word
  let p := p₂ ++ [(opening,ack.val)]
  (p, if choice (S K f (n := n)) key.val br.val = some true then
      first.2 * (Q.transition first.1 mask (some key) * (Q.transition p₁ hash (some br) * Q.transition p₂ opening (some ack)))
    else 0)

def earlyOnTree (tree : NativeHonestTree.Tree) (σ pad₁ : Bits (N K f (n := n)))
    (a : Early K f (n := n) (messages := messages)) : Transcript × ℝ :=
  let p := offeredOnTree K f Q tree σ pad₁ a
  (p.1, if ((S K f).recordedFirst (T K f h A) p.1).isSome then p.2 else 0)

def early (a : Early K f (n := n) (messages := messages)) (z : FallbackLaw.Other K f (n := n)) :=
  earlyOnTree K f h A Q (z.2.2.1.firstTree (image (f n))) z.1 z.2.2.2 a

private theorem keep (p : Transcript) (u v : Prop) [Decidable u] [Decidable v] (m : ℝ) :
    (p,if u ∧ v then m else 0) = (p, if v then (if u then m else 0) else 0) := by
  by_cases a : u <;> by_cases b : v <;> simp [a,b]

theorem selected_early (s : RecursiveTape.SenderTape K f (n := n)) (a : Early K f (n := n) (messages := messages)) :
    PrefixHiding.firstCheckpoint Q (S K f) (T K f h A) (s,a) =
      early K f h A Q a (FallbackLaw.split K f h A true s).1 := by
  simp only [PrefixHiding.firstCheckpoint,early,earlyOnTree,offeredOnTree,FallbackLaw.split,ite_true,
    funext (SelectedOpening.selected_firstSend K f h A s), SelectedOpening.selected_firstOpen K f h A s,
    maskWire, SelectedFallback.selected_firstPrivate K f h A s,SelectedFallback.firstValue,
    SelectedFallback.fallbacks,MembershipTape.nativeTape, firstOpening_eq_firstTree]
  exact keep _ _ _ _

theorem early_assemble (a : Early K f (n := n) (messages := messages)) (σ pad₁ : Bits (N K f (n := n)))
    (seed : Bits (S K f (n := n)).seedWidth) (p : Disclosure (D n) (selectedShape K f h A))
    (r : Residual n (selectedShape K f h A)) (hp : p ∈ (publicLaw (f n) _).support)
    (hr : r ∈ (residualLaw (f n) _ p).support) :
    early K f h A Q a (σ,seed,assemble (sourceCode (D := D) (n := n)) _ p r,pad₁) =
      earlyOnTree K f h A Q (firstFromDisclosure (imageCode (D := D) (n := n)) _ p) σ pad₁ a := by
  unfold early
  apply congrArg (fun t => earlyOnTree K f h A Q t σ pad₁ a)
  apply firstTree_assemble (f n) _ _ _ _ _ _ _ hp hr
  exact image_pad (f n)

end
end OwfCommit.EarlyDisclosure
