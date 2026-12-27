import OwfCommit.Extraction.CHV.HistoryEffect
import OwfCommit.Extraction.CHV.LeafScore
import OwfCommit.Extraction.CHV.NativeSchedule

/-! An invalid completed row can be omitted from the acceptance sum.
Every continuation of the actual binary sender preserves its earlier
bank slots, and the terminal decoder checks the offending exchange. -/
namespace OwfCommit.CHVDecodeFailure
open Matrix ClassicalInteraction InteractiveHashing HeavyParentInstrument CHVGlobalPadding
open CHVExecutionPrefix CHVHistoryRouter CHVStoppedHistory CHVPublicSchedule
open CHVNativeSchedule CHVRetainedTag CHVFullSpaceNode
open scoped Classical
noncomputable section
attribute [local instance] nodeFintype
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable {d : ℕ} {Q : Type} (P : (pos w : ℕ) → Q → Bits w → Program (Option (Bool × Q)) d)
  {r k p : ℕ} {q : Q} {m pos : ℕ} {ctrl : Q}
local notation "B" => Bank (Slot P r k p q)
local notation "Top" => Prefix P r k p q

theorem decode_bad (bank : B) (t : Top (m+1) pos ctrl) (valid : Stored P bank t)
    (y : Bits (k+m+1)) (h : Bits (k+m)) (s : Workspace (P pos (k+m) ctrl))
    (read : readRoot P (context P t) bank = s)
    (bad : live (P pos (k+m) ctrl) y h false s = none) (tail : Transcript) :
    decode P bank (advance p (wire P t) y h ++ tail) = none := by
  rw [advance,List.append_assoc,decoded P bank t valid,List.singleton_append,← (length_eq P t).2]
  suffices CHVStoppedHistory.decodeFrom P bank (m+1) pos ctrl (context P t)
      (([CHVIdealStrategy.want y h],encodeRow pos h) :: tail) = none by
    rw [this,Option.map_none]
  apply CHVLeafScore.decodeFrom_bad_exchange
  rintro ⟨⟨g,a,i⟩,b,next,got,eh,eb,rep⟩
  have hh : h = g := by
    have := congrArg (decodeRow (k+m) pos) eh
    simpa using this
  subst g
  have bit : b = CHVIdealStrategy.want y h := (List.cons.inj eb).1.symm
  let l : Live (P pos (k+m) ctrl) y h := ⟨a,i,b,next,rep,bit⟩
  have eqs : s = some ⟨h,a,i⟩ := read.symm.trans got
  rw [eqs,show live (P pos (k+m) ctrl) y h false (some ⟨h,a,i⟩) = some l from live_tag _ _ _ l] at bad
  contradiction

/-- It suffices to know the bank after the completed row. Future calls
can change all later slots, and the matrix on this entire block vanishes. -/
theorem zero_continuation (bank : B) (t : Top (m+1) pos ctrl) (valid : Stored P bank t)
    (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2) (T : PublicTranscript r k × Q → Operator d)
    (y : Bits (k+m+1)) (h : Bits (k+m)) (s : Workspace (P pos (k+m) ctrl))
    (read : readRoot P (context P t) bank = s) (bad : live (P pos (k+m) ctrl) y h false s = none)
    (plan : Plan m) (target : Bits (k+m)) :
    let A : Matrix (Global P r k p q) (Global P r k p q) ℂ := CHVPublicSchedule.effect P (r := r) (k := k) (p := p) (q := q) η hp hu (CHVHistoryEffect.terminal P T)
      m plan (advance p (wire P t) y h) target
    (bankInjection P bank)ᴴ * A * bankInjection P bank = (0 : Operator d) := by
  dsimp only
  apply CHVHistoryEffect.compression_zero P bank ((wire P t).length+1)
  apply CHVHistoryEffect.rejects P η hp hu T bank _ m plan _ target (by rw [advance_length])
  intro suffix other same
  have kept : Stored P other t := stored_past P bank other t valid fun a ha => same a (by omega)
  have here : readRoot P (context P t) other = s := by
    rw [readRoot, same _ (by change (depth P ((context P t).node (.inl ()))).val < _; rw [here_depth]; omega)]
    exact read
  exact decode_bad P other t kept y h s here bad suffix

end
end OwfCommit.CHVDecodeFailure
