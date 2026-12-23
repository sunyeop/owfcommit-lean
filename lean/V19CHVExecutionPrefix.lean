import V19CHVCutTerminal

/-! A prefix grows from the root, so its last private control, its
remaining public row width, and its memory bank have the types used by
the CHV recursion. The next row may be the last one. -/
namespace OwfCommit.V19CHVExecutionPrefix
open InteractiveHashing V19HeavyParentInstrument V19CHVHistoryRouter V19CHVGlobalPadding
open V19CHVStoppedHistory
open scoped Classical
noncomputable section
attribute [local instance] nodeFintype
set_option quotPrecheck false
variable {d : ℕ} {Q : Type} (P : (pos w : ℕ) → Q → Bits w → Program (Option (Bool × Q)) d)
variable (r k p : ℕ) (q : Q)

inductive Prefix : (m pos : ℕ) → Q → Type
  | start : Prefix r p q
  | snoc {m pos : ℕ} {ctrl : Q} (t : Prefix (m+1) pos ctrl)
       (row : Bits (k+m)) (a : (P pos (k+m) ctrl row).Path) (i : Fin ((P pos (k+m) ctrl row).instrument.rank a))
       (b : Bool) (next : Q) (ok : (P pos (k+m) ctrl row).report a = some (b,next)) :
       Prefix m (pos+1) next

variable {r k p q}
local notation "Top" => Prefix P r k p q
local notation "Bank₀" => Bank (Slot P r k p q)
local notation "Ctx" => Context P (r := r) (k := k) (p := p) (q := q)
variable {m pos : ℕ} {ctrl : Q}

def context : {m pos : ℕ} → {ctrl : Q} → Top m pos ctrl → Ctx m pos ctrl
  | _,_,_,.start => Context.initial P
  | _,_,_,.snoc t h a _ _ _ ok => (context t).next P h a ok

def wire : {m pos : ℕ} → {ctrl : Q} → Top m pos ctrl → Transcript
  | _,_,_,.start => []
  | _,_,_,.snoc (pos := pos) t h _ _ b _ _ => wire t ++ [([b],encodeRow pos h)]

def extend : {m pos : ℕ} → {ctrl : Q} → Top m pos ctrl → Walk P m k pos ctrl → Walk P r k p q
  | _,_,_,.start => id
  | _,_,_,.snoc t h a _ b q' ok => fun w => extend t (.next _ _ _ _ h a b q' ok w)

theorem extend_visited (t : Top m pos ctrl) (w : Walk P m k pos ctrl) :
    visited P (extend P t w) = (context P t).node (visited P w) := by
  induction t with
  | start => rfl
  | snoc t h a i b q' ok ih => exact ih (.next _ _ _ _ h a b q' ok w)

theorem extend_wire (t : Top m pos ctrl) (w : Walk P m k pos ctrl) :
    transcript P (extend P t w) = wire P t ++ transcript P w := by
  induction t with
  | start => rfl
  | snoc t h a i b q' ok ih =>
    rw [extend,ih,wire,List.append_assoc]
    rfl

theorem length_eq (t : Top m pos ctrl) : (wire P t).length + m = r ∧ pos = p + (wire P t).length := by
  induction t with
  | start => simp [wire]
  | snoc t h a i b q' ok ih =>
    simp only [wire,List.length_append,List.length_cons,List.length_nil] at *
    omega

def Stored (bank : Bank₀) : {m pos : ℕ} → {ctrl : Q} → Top m pos ctrl → Prop
  | _,_,_,.start => True
  | _,_,_,.snoc t h a i _ _ _ => Stored bank t ∧ bank (depth P ((context P t).node (.inl ()))) =
      recordWord P (context P t) ⟨h,a,i⟩

theorem extend_encoded (bank : Bank₀) (t : Top m pos ctrl) (w : Walk P m k pos ctrl)
    (old : Stored P bank t) (tail : Encoded P bank (context P t) w) :
    Encoded P bank (Context.initial P) (extend P t w) := by
  induction t with
  | start => exact tail
  | snoc t h a i b q' ok ih =>
    exact ih (.next _ _ _ _ h a b q' ok w) old.1 ⟨⟨i,old.2⟩,tail⟩

def here (t : Top (m+1) pos ctrl) := extend P t (.here m k pos ctrl)

theorem here_wire (t : Top (m+1) pos ctrl) : transcript P (here P t) = wire P t := by
  rw [here,extend_wire]
  exact List.append_nil _

theorem here_node (t : Top (m+1) pos ctrl) : visited P (here P t) = (context P t).node (.inl ()) :=
  extend_visited P t _

theorem here_site (t : Top (m+1) pos ctrl) : location P r k p q (visited P (here P t)) =
    (⟨pos,k+m,ctrl⟩ : Site Q) := (congrArg (location P r k p q) (here_node P t)).trans ((context P t).site _)

theorem here_depth (t : Top (m+1) pos ctrl) :
    (depth P ((context P t).node (.inl ()))).val = (wire P t).length := by
  rw [← here_node,visited_depth,← transcript_length,here_wire]

theorem stored_past (bank other : Bank₀) (t : Top m pos ctrl) (old : Stored P bank t)
    (same : ∀ i : Fin r, i.val < (wire P t).length → other i = bank i) : Stored P other t := by
  induction t with
  | start => trivial
  | snoc t h a i b q' ok ih =>
    have size : (wire P (.snoc t h a i b q' ok)).length = (wire P t).length+1 := by simp [wire]
    constructor
    · exact ih old.1 fun j before => same j (by rw [size]; omega)
    · exact (same _ (by rw [size,here_depth]; omega)).trans old.2

def put (bank : Bank₀) (t : Top (m+1) pos ctrl)
    (rec : RecordAt P (⟨pos,k+m,ctrl⟩ : Site Q)) : Bank₀ :=
  Function.update bank (depth P ((context P t).node (.inl ()))) (recordWord P (context P t) rec)

theorem put_stored (bank : Bank₀) (t : Top (m+1) pos ctrl) (h : Bits (k+m)) (a : (P pos (k+m) ctrl h).Path)
    (i : Fin ((P pos (k+m) ctrl h).instrument.rank a)) (b : Bool) (next : Q)
    (ok : (P pos (k+m) ctrl h).report a = some (b,next)) (old : Stored P bank t) :
    Stored P (put P bank t ⟨h,a,i⟩) (.snoc t h a i b next ok) := by
  constructor
  · apply stored_past P bank _ t old
    intro j hj
    have ne : j ≠ depth P ((context P t).node (.inl ())) := by
      rintro rfl
      rw [here_depth] at hj
      exact (Nat.lt_irrefl _ hj)
    exact Function.update_of_ne ne _ _
  · exact Function.update_self _ _ _

theorem put_blank (bank : Bank₀) (t : Top (m+1) pos ctrl) (rec : RecordAt P (⟨pos,k+m,ctrl⟩ : Site Q))
    (prior : V19CHVHistoryAdvance.BlankFrom P bank (wire P t).length) :
    V19CHVHistoryAdvance.BlankFrom P (put P bank t rec) ((wire P t).length+1) := by
  intro j later
  have ne : j ≠ depth P ((context P t).node (.inl ())) := by
    rintro rfl
    rw [here_depth] at later
    omega
  exact (Function.update_of_ne ne _ _).trans (prior j (by omega))

def joinTyped : {m pos : ℕ} → {ctrl : Q} → Top m pos ctrl → PublicTranscript m k → PublicTranscript r k
  | _,_,_,.start, tail => tail
  | _,_,_,.snoc t h _ _ b _ _, tail => joinTyped t ((h,b),tail)

open private OwfCommit.V19CHVStoppedHistory.afterReport_congr OwfCommit.V19CHVStoppedHistory.afterReport from V19CHVStoppedHistory

theorem decoded (bank : Bank₀) (t : Top m pos ctrl) (stored : Stored P bank t) (suffix : Transcript) :
    decode P bank (wire P t ++ suffix) =
      (V19CHVStoppedHistory.decodeFrom P bank m pos ctrl (context P t) suffix).map (fun out => (joinTyped P t out.1,out.2)) := by
  induction t generalizing suffix with
  | start => simp [wire,context,joinTyped,decode]
  | @snoc m pos ctrl t h a i b q' ok ih =>
    rw [wire,List.append_assoc,ih stored.1]
    simp only [List.singleton_append,V19CHVStoppedHistory.decodeFrom,readRoot_encoded P (context P t) bank ⟨h,a,i⟩ stored.2,
      bind,Option.bind,ite_true]
    rw [OwfCommit.V19CHVStoppedHistory.afterReport_congr P (context P t) h a _ _ ok]
    simp only [OwfCommit.V19CHVStoppedHistory.afterReport,ite_true,Option.map_map]
    rfl

end
end OwfCommit.V19CHVExecutionPrefix
