import OwfCommit.Protocol.HonestImplementation.RuleBudget

/-! Apply the checked-disclosure cap exactly at the only slot with no syntactic upper width. -/
namespace OwfCommit.HonestImplementationCopyBudget

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmPair
open TwoPhaseCommitment InteractiveHashing HonestOpening
open GraphWire (frame encodeVector encodeVector_length)
open TreeOpeningCodec (firstEncode treeEncode unary)
open NativeHonestTree (Shape NodeSpec)
open HonestImplementationStamp (mark template expected)
open WordAlgorithmTrace (record body body_append body_cons)
open HonestImplementationPrefix (transcript_eq)
open HonestImplementationLimits (markSize)
open HonestImplementationCodec (Canonical)
open TwoPhaseCommitment.CopySetup (Header firstPart)
open NativeHonestTree (guardedWire)
open HonestImplementationPayload (cap unitSize)
open ExchangeGrammar (ExchangeRule ExchangeRules CopyFormat copyFormat phaseRules rowRules atExchange openingGate)
open HonestImplementationOrder (emit Supply)
open NativeTape.Reader (Jobs firstSources firstParents secondOrder)
open HonestImplementationRuleBudget (Small phaseSize line guard phase empty silent atIndex)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def limit (D : CopyFormat) (c : ℕ) :=
  phaseSize D.first + phaseSize D.second + D.outputWidth + D.keyWidth + D.digestWidth +
    D.seedWidth + c + 1

theorem early (D : CopyFormat) (c : ℕ) :
    ∀ r ∈ D.openerPrefix, Small (limit D c) r := by
  intro r h
  simp only [CopyFormat.openerPrefix,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with e | rfl | rfl
  · exact phase (by unfold limit; omega) _ e
  · exact ⟨HonestImplementationRuleBudget.size (by unfold limit; omega),
      HonestImplementationRuleBudget.size (by unfold limit; omega)⟩
  · exact ⟨HonestImplementationRuleBudget.size (by unfold limit; omega),
      HonestImplementationRuleBudget.size (by unfold limit; omega)⟩

theorem ack (D : CopyFormat) (c : ℕ) (w : Word) (e : (w == [true]) = true) :
    w.length ≤ limit D c := by
  rw [beq_iff_eq.mp e]
  change 1 ≤ _
  unfold limit
  omega

theorem next (D : CopyFormat) (c : ℕ) (t : Transcript) (g : Word → Bool)
    (ok : t.length = D.firstRounds + 2 → D.choseSecond t = true →
      ∀ w, g w = true → w.length ≤ D.outputWidth + c) :
    Small (limit D c) (guard (D.next t) g) := by
  rw [CopyFormat.next,CopyFormat.rules,CopyFormat.remaining]
  split
  · rename_i choose
    rw [List.cons_append]
    apply HonestImplementationRuleBudget.split (early D c)
    · intro r hr
      rw [List.mem_append,List.mem_singleton] at hr
      rcases hr with h | rfl
      · exact phase (by unfold limit; omega) _ h
      · exact ⟨HonestImplementationRuleBudget.size (by unfold limit; omega),empty⟩
    · intro eq
      rw [CopyFormat.openerPrefix_length] at eq
      refine ⟨?_,ack D c⟩
      exact fun w hw => (ok eq choose w (Bool.and_eq_true_iff.mp hw).2).trans (by unfold limit; omega)
  · apply HonestImplementationRuleBudget.split (early D c)
    · intro r h
      obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
      exact silent _
    · intro _
      refine ⟨?_,ack D c⟩
      exact fun w hw => HonestImplementationRuleBudget.size (k := D.seedWidth+1)
        (by unfold limit; omega) w (Bool.and_eq_true_iff.mp hw).1

theorem copy {H : Primitives} {n a b s d : ℕ} (S : CopySetup H n)
    {T : TreeCode H n a b s d} {F : Shape} (C : Canonical F T)
    (rounds : (copyFormat F S).firstRounds = a) (t : Transcript) :
    Small (limit (copyFormat F S) (cap F)) (guard ((copyFormat F S).next t) (openingGate T S t)) := by
  apply next
  intro e choose w ok
  unfold CopyFormat.choseSecond at choose
  rw [rounds] at e choose
  rw [openingGate,ite_eq_left ⟨e,beq_iff_eq.mp choose⟩] at ok
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨h,_,u⟩ := Option.bind_eq_some_iff.mp hz
  exact HonestImplementationPayload.checked C u

end OwfCommit.HonestImplementationCopyBudget
