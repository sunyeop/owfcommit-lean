import V19HonestProofPayload
import V19HonestProofOrder

/-! Uniform length caps on both directions of a public rule, including out-of-range slots. -/
namespace OwfCommit.V19HonestProofRuleBudget

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofPair
open TwoPhaseCommitment InteractiveHashing HonestOpening
open GraphWire (frame encodeVector encodeVector_length)
open TreeOpeningCodec (firstEncode treeEncode unary)
open NativeHonestTree (Shape NodeSpec)
open V19HonestProofStamp (mark template expected)
open V19RoutineProofTrace (record body body_append body_cons)
open V19HonestProofPrefix (transcript_eq)
open V19HonestProofLimits (markSize)
open V19HonestProofCodec (Canonical)
open TwoPhaseCommitment.CopySetup (Header firstPart)
open NativeHonestTree (guardedWire)
open V19HonestProofPayload (cap unitSize)
open V19Abort (ExchangeRule ExchangeRules CopyFormat copyFormat phaseRules rowRules atExchange openingGate)
open V19HonestProofOrder (emit Supply)
open NativeTape.Reader (Jobs firstSources firstParents secondOrder)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19Abort.blank OwfCommit.V19Abort.reject from V19Abort

structure Small (B : ℕ) (r : ExchangeRule) : Prop where
  sender : ∀ w, r.senderOK w = true → w.length ≤ B
  reply : ∀ w, r.replyOK w = true → w.length ≤ B

theorem empty {B : ℕ} (w : Word) (ok : w.isEmpty = true) : w.length ≤ B := by
  rw [List.isEmpty_iff.mp ok]
  exact Nat.zero_le _

theorem size {B k : ℕ} (le : k ≤ B) (w : Word) (ok : (w.length == k) = true) :
    w.length ≤ B :=
  (beq_iff_eq.mp ok).le.trans le

theorem reject (B : ℕ) : Small B OwfCommit.V19Abort.reject :=
  ⟨fun _ h => by contradiction,fun _ h => by contradiction⟩

theorem silent (B : ℕ) : Small B OwfCommit.V19Abort.blank := ⟨empty,empty⟩

theorem rows {m k pos B : ℕ} (le : pos + k + m ≤ B) :
    ∀ r ∈ rowRules m k pos, Small B r := by
  induction m generalizing pos with
  | zero => simp [rowRules]
  | succ m ih =>
    intro r h
    rw [rowRules,List.mem_cons,List.mem_cons] at h
    rcases h with rfl | rfl | h
    · refine ⟨empty,?_⟩
      intro w ok
      have e := V19HonestProofLimits.row (m := k+m) (pos := pos) (w := w) ok
      omega
    · exact ⟨size (by omega),empty⟩
    · exact ih (by omega) _ h

def line (N : NodeSpec) := ones (N.outputWidth + N.challenges)
def phaseSize (J : Jobs) := (emit line J).length

theorem line_le {J : Jobs} {p : ℕ × NodeSpec} (h : p ∈ J) :
    p.2.outputWidth + p.2.challenges ≤ phaseSize J := by
  induction J with
  | nil => contradiction
  | cons v rest ih =>
    have E : phaseSize (v::rest) = v.2.outputWidth+v.2.challenges+phaseSize rest := by
      simp [phaseSize,emit,line,ones]
    rw [E]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

theorem phase {B : ℕ} {J : Jobs} (le : phaseSize J ≤ B) : ∀ r ∈ phaseRules J, Small B r := by
  intro r e
  obtain ⟨⟨j,N⟩,h,f⟩ := List.mem_flatMap.mp e
  exact rows (m := N.challenges) (k := N.outputWidth) (pos := 0) (by
    rw [zero_add]; exact (line_le h).trans le) r f

theorem atIndex {B : ℕ} {l : ExchangeRules} (ok : ∀ r ∈ l, Small B r)
    (i : ℕ) : Small B (atExchange l i) := by
  unfold atExchange
  cases h : l[i]? with
  | none => exact reject B
  | some e => exact ok e (List.mem_of_getElem? h)

def guard (r : ExchangeRule) (g : Word → Bool) : ExchangeRule :=
  ⟨fun w => r.senderOK w && g w,r.replyOK⟩

theorem Small.guard {B : ℕ} {r : ExchangeRule} (h : Small B r) (g : Word → Bool) :
    Small B (guard r g) :=
  ⟨fun w e => h.sender w (Bool.and_eq_true_iff.mp e).1,h.reply⟩

theorem split {B : ℕ} {l t : ExchangeRules} {e : ExchangeRule} {g : Word → Bool} {i : ℕ}
    (L : ∀ r ∈ l, Small B r) (T : ∀ r ∈ t, Small B r)
    (E : i = l.length → Small B (guard e g)) :
    Small B (guard (atExchange (l ++ e :: t) i) g) := by
  by_cases h : i < l.length
  · rw [atExchange,List.getElem?_append_left h]
    exact (atIndex L i).guard _
  · rw [atExchange,List.getElem?_append_right (Nat.le_of_not_lt h)]
    cases z : i-l.length with
    | zero => exact E (by omega)
    | succ j => exact (atIndex T j).guard _

end OwfCommit.V19HonestProofRuleBudget
