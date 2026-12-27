import OwfCommit.Extraction.CHV.RoutedGate

/-! Decode the native node from the completed public exchanges and the
earlier depth-bank tags. The current query row is supplied separately
and the current and future workspaces are never inspected. -/
namespace OwfCommit.CHVHistoryRouter

open InteractiveHashing CHVGlobalPadding HeavyParentInstrument
open scoped Classical
noncomputable section

open private OwfCommit.CHVGlobalPadding.encodeSlot from OwfCommit.Extraction.CHV.GlobalPadding

attribute [local instance] CHVGlobalPadding.nodeFintype

variable {Q : Type} {d : ℕ} (P : (pos w : ℕ) → Q → Bits w → Program (Option (Bool × Q)) d)
  {r k p : ℕ} {q : Q}

local notation "Nodes" => (Node P r k p q)
local notation "Bank" => (CHVGlobalPadding.Bank (Slot P r k p q))

abbrev RecordAt (site : Site Q) :=
  Σ h : Bits site.width, Σ a : (P site.pos site.width site.coord h).Path,
    Fin ((P site.pos site.width site.coord h).instrument.rank a)

abbrev Record (n : Nodes) := RecordAt P (location P r k p q n)

/-- Invert the actual prefix of the shared slot used by this node.
Zero is blank. Values beyond the node's native width are unused padding. -/
def decodeSlot (n : Nodes) (word : Slot P r k p q (depth P n)) : Option (Record P n) :=
  match word.val with
  | 0 => none
  | a+1 => if h : a < Fintype.card (Record P n) then
      some ((Fintype.equivFin (Record P n)).symm ⟨a,h⟩)
    else none

@[simp] theorem decodeSlot_blank (n : Nodes) : decodeSlot P n 0 = none := rfl

@[simp] theorem decodeSlot_encoded (n : Nodes) (a : Record P n) :
    decodeSlot P n (slotEmbedding P r k p q n (some a)) = some a := by
  change (if h : (Fintype.equivFin (Record P n) a).val < Fintype.card (Record P n) then
    some ((Fintype.equivFin (Record P n)).symm ⟨(Fintype.equivFin (Record P n) a).val,h⟩) else none) = _
  rw [dite_eq_left (Fintype.equivFin (Record P n) a).isLt]
  exact congrArg some ((Fintype.equivFin (Record P n)).symm_apply_apply a)

theorem decodeSlot_unused (n : Nodes) (word : Slot P r k p q (depth P n))
    (unused : Fintype.card (Record P n) < word.val) : decodeSlot P n word = none := by
  unfold decodeSlot
  split
  · omega
  · rw [dite_eq_right (by omega)]

theorem decodeSlot_some (n : Nodes) (word : Slot P r k p q (depth P n)) (a : Record P n)
    (ok : decodeSlot P n word = some a) : word = slotEmbedding P r k p q n (some a) := by
  unfold decodeSlot at ok
  split at ok
  · contradiction
  · rename_i i hw
    split at ok
    · rename_i small
      have key := Option.some.inj ok
      subst a
      apply Fin.ext
      change word.val = (Fintype.equivFin (Record P n) ((Fintype.equivFin (Record P n)).symm ⟨i,small⟩)).val+1
      rw [Equiv.apply_symm_apply,hw]
    · contradiction

/-- Keep the current node relative to the root of the allocated bank.
The continuation's typed site is preserved when it is embedded. -/
structure Context (m pos : ℕ) (ctrl : Q) where
  node : Node P m k pos ctrl → Nodes
  site : ∀ a, location P r k p q (node a) = location P m k pos ctrl a

def Context.initial : Context P (r := r) (k := k) (p := p) (q := q) r p q :=
  ⟨id,fun _ => rfl⟩

def Context.next {m pos : ℕ} {ctrl : Q} (C : Context P (r := r) (k := k) (p := p) (q := q) (m+1) pos ctrl)
    (h : Bits (k+m)) (a : (P pos (k+m) ctrl h).Path) {b : Bool} {ctrl' : Q}
    (ok : (P pos (k+m) ctrl h).report a = some (b,ctrl')) :
    Context P (r := r) (k := k) (p := p) (q := q) m (pos+1) ctrl' where
  node t := C.node (child P m k pos ctrl h a ok t)
  site t := (C.site _).trans (child_location P m k pos ctrl h a ok t)

section RootRead

variable {m pos : ℕ} {ctrl : Q}
  (C : Context P (r := r) (k := k) (p := p) (q := q) (m+1) pos ctrl)

private abbrev root := C.node (.inl ())
private abbrev rootDepth := depth P (root P C)
private abbrev RootRecord := RecordAt P (⟨pos,k+m,ctrl⟩ : Site Q)

private def rootRecords : Record P (root P C) ≃ RootRecord P (m := m) (k := k) (pos := pos) (ctrl := ctrl) :=
  Equiv.cast (congrArg (RecordAt P) (C.site (.inl ())))

def recordWord (a : RootRecord P (m := m) (k := k) (pos := pos) (ctrl := ctrl)) :
    Slot P r k p q (rootDepth P C) :=
  slotEmbedding P r k p q (root P C) (some ((rootRecords P C).symm a))

def readRoot (bank : Bank) : Option (RootRecord P (m := m) (k := k) (pos := pos) (ctrl := ctrl)) :=
  (decodeSlot P (root P C) (bank (rootDepth P C))).map (rootRecords P C)

@[simp] theorem readRoot_encoded (bank : Bank) (a : RootRecord P (m := m) (k := k) (pos := pos) (ctrl := ctrl))
    (stored : bank (rootDepth P C) = recordWord P C a) : readRoot P C bank = some a := by
  simp [readRoot,stored,recordWord]

theorem readRoot_some (bank : Bank) (a : RootRecord P (m := m) (k := k) (pos := pos) (ctrl := ctrl))
    (ok : readRoot P C bank = some a) : bank (rootDepth P C) = recordWord P C a := by
  obtain ⟨b,decode,same⟩ := Option.map_eq_some_iff.mp ok
  rw [recordWord,← same,Equiv.symm_apply_apply]
  exact decodeSlot_some P _ _ _ decode

end RootRead

private def afterReport {m pos : ℕ} {ctrl : Q}
    (C : Context P (r := r) (k := k) (p := p) (q := q) (m+1) pos ctrl)
    (h : Bits (k+m)) (a : (P pos (k+m) ctrl h).Path) (response : Message)
    (resume : (ctrl' : Q) → Context P (r := r) (k := k) (p := p) (q := q) m (pos+1) ctrl' →
      Option (Walk P m k (pos+1) ctrl'))
    (out : Option (Bool × Q)) (ok : (P pos (k+m) ctrl h).report a = out) :
    Option (Walk P (m+1) k pos ctrl) :=
  match out with
  | none => none
  | some (b,ctrl') =>
    if response = [b] then
      (resume ctrl' (C.next P h a ok)).map (.next m k pos ctrl h a b ctrl' ok)
    else none

private theorem afterReport_congr {m pos : ℕ} {ctrl : Q}
    (C : Context P (r := r) (k := k) (p := p) (q := q) (m+1) pos ctrl)
    (h : Bits (k+m)) (a : (P pos (k+m) ctrl h).Path) (response : Message)
    (resume : (ctrl' : Q) → Context P (r := r) (k := k) (p := p) (q := q) m (pos+1) ctrl' →
      Option (Walk P m k (pos+1) ctrl'))
    {out : Option (Bool × Q)} (ok : (P pos (k+m) ctrl h).report a = out) :
    afterReport P C h a response resume ((P pos (k+m) ctrl h).report a) rfl =
      afterReport P C h a response resume out ok := by
  cases ok
  rfl

/-- Reconstruct the live path by consuming one completed public exchange
at a time. Only the slot for the current completed exchange is decoded.
The stored receiver row and the native response must both match. -/
def routeWalk (bank : Bank) : (m pos : ℕ) → (ctrl : Q) →
    Context P (r := r) (k := k) (p := p) (q := q) m pos ctrl →
    Transcript → Option (Walk P m k pos ctrl)
  | 0, _, _, _, _ => none
  | m+1, pos, ctrl, _, [] => some (.here m k pos ctrl)
  | m+1, pos, ctrl, C, (response, wire) :: tailWire => do
    let ⟨h,a,_⟩ ← readRoot P C bank
    if wire = encodeRow pos h then
      afterReport P C h a response (fun ctrl' D => routeWalk bank m (pos+1) ctrl' D tailWire)
        ((P pos (k+m) ctrl h).report a) rfl
    else none

/-- The caller supplies the public completed prefix and the bank register.
The returned live node is computed internally or the route is dead. -/
def route (bank : Bank) (history : Transcript) : Option Nodes :=
  (routeWalk P bank r p q (Context.initial P) history).map (visited P)

/-- Serialize the public part of an actual legal walk. -/
def transcript {m pos : ℕ} {ctrl : Q} : Walk P m k pos ctrl → Transcript
  | .here .. => []
  | .next _ _ pos _ h _ b _ _ tail => ([b],encodeRow pos h) :: transcript tail

/-- A legal walk's fine rank need only be present in the slots touched
by its completed exchanges. Unexamined slots may hold any state tag. -/
def Encoded (bank : Bank) : {m pos : ℕ} → {ctrl : Q} →
    Context P (r := r) (k := k) (p := p) (q := q) m pos ctrl → Walk P m k pos ctrl → Prop
  | _, _, _, _, .here .. => True
  | _, _, _, C, .next _ _ _ _ h a _ _ ok tail =>
    (∃ i, bank (rootDepth P C) = recordWord P C ⟨h,a,i⟩) ∧
      Encoded bank (C.next P h a ok) tail

theorem routeWalk_encoded (bank : Bank) {m pos : ℕ} {ctrl : Q}
    (walk : Walk P m k pos ctrl) (C : Context P (r := r) (k := k) (p := p) (q := q) m pos ctrl)
    (encoded : Encoded P bank C walk) :
    routeWalk P bank m pos ctrl C (transcript P walk) = some walk := by
  induction walk with
  | here => rfl
  | next m k pos ctrl h a b ctrl' ok tail ih =>
    obtain ⟨⟨i,stored⟩,validTail⟩ := encoded
    have next := ih bank (C.next P h a ok) validTail
    simp only [routeWalk,transcript,readRoot_encoded P C bank ⟨h,a,i⟩ stored,bind,Option.bind,ite_true]
    rw [afterReport_congr P C h a _ _ ok]
    simp only [afterReport,ite_true,next,Option.map_some]

theorem route_encoded (bank : Bank) (walk : Walk P r k p q)
    (encoded : Encoded P bank (Context.initial P) walk) :
    route P bank (transcript P walk) = some (visited P walk) := by
  unfold route
  rw [routeWalk_encoded P bank walk _ encoded]
  rfl

/-- Every accepted route has a witness consisting of the actual encoded
fine records. This characterizes rejection for malformed words, foreign
decoded row tags, missing reports, and incorrect response bits. -/
theorem routeWalk_sound (bank : Bank) {m pos : ℕ} {ctrl : Q}
    (C : Context P (r := r) (k := k) (p := p) (q := q) m pos ctrl)
    (history : Transcript) (walk : Walk P m k pos ctrl)
    (ok : routeWalk P bank m pos ctrl C history = some walk) :
    transcript P walk = history ∧ Encoded P bank C walk := by
  induction m generalizing pos ctrl history with
  | zero => simp [routeWalk] at ok
  | succ m ih =>
    rcases history with _ | ⟨⟨response,wire⟩,tailWire⟩
    · simp only [routeWalk,Option.some.injEq] at ok
      cases ok
      exact ⟨rfl,trivial⟩
    cases stored : readRoot P C bank with
    | none => simp [routeWalk,stored,bind,Option.bind] at ok
    | some entry =>
      obtain ⟨h,a,i⟩ := entry
      by_cases rightRow : wire = encodeRow pos h
      · simp only [routeWalk,stored,bind,Option.bind,rightRow,ite_true] at ok
        cases report : (P pos (k+m) ctrl h).report a with
        | none =>
          rw [afterReport_congr P C h a _ _ report] at ok
          exact nomatch ok
        | some out =>
          obtain ⟨b,ctrl'⟩ := out
          rw [afterReport_congr P C h a _ _ report] at ok
          by_cases rightResponse : response = [b]
          · simp only [afterReport,rightResponse,ite_true] at ok
            obtain ⟨next,ran,rfl⟩ := Option.map_eq_some_iff.mp ok
            obtain ⟨written,legal⟩ := ih (C.next P h a report) tailWire next ran
            exact ⟨by simp only [transcript,rightResponse,rightRow,written],
              ⟨⟨i,readRoot_some P C bank ⟨h,a,i⟩ stored⟩,legal⟩⟩
          · simp [afterReport,rightResponse] at ok
      · simp [routeWalk,stored,bind,Option.bind,rightRow] at ok

theorem route_some_iff (bank : Bank) (history : Transcript) (node : Nodes) :
    route P bank history = some node ↔ ∃ walk : Walk P r k p q,
      transcript P walk = history ∧ Encoded P bank (Context.initial P) walk ∧ visited P walk = node := by
  constructor
  · intro routed
    obtain ⟨walk,ran,seen⟩ := Option.map_eq_some_iff.mp routed
    obtain ⟨written,stored⟩ := routeWalk_sound P bank (Context.initial P) history walk ran
    exact ⟨walk,written,stored,seen⟩
  · rintro ⟨walk,rfl,stored,rfl⟩
    exact route_encoded P bank walk stored

theorem route_none_iff (bank : Bank) (history : Transcript) :
    route P bank history = none ↔ ¬ ∃ walk : Walk P r k p q,
      transcript P walk = history ∧ Encoded P bank (Context.initial P) walk := by
  constructor
  · rintro dead ⟨walk,rfl,stored⟩
    rw [route_encoded P bank walk stored] at dead
    contradiction
  · intro bad
    cases seen : route P bank history with
    | none => rfl
    | some node =>
      obtain ⟨walk,written,stored,_⟩ := (route_some_iff P bank history node).mp seen
      exact (bad ⟨walk,written,stored⟩).elim

private theorem rootDepth_val {m pos : ℕ} {ctrl : Q}
    (C : Context P (r := r) (k := k) (p := p) (q := q) (m+1) pos ctrl) :
    (rootDepth P C).val = pos-p := by
  change (location P r k p q (C.node (.inl ()))).pos-p = pos-p
  exact congrArg (fun site : Site Q => site.pos-p) (C.site (.inl ()))

/-- Equal past slots give equal routing results, even when the current
and all future workspaces differ. -/
theorem routeWalk_past {m pos : ℕ} {ctrl : Q}
    (C : Context P (r := r) (k := k) (p := p) (q := q) m pos ctrl)
    (history : Transcript) (bank other : Bank) (later : p ≤ pos)
    (past : ∀ i : Fin r, i.val < pos-p+history.length → bank i = other i) :
    routeWalk P bank m pos ctrl C history = routeWalk P other m pos ctrl C history := by
  induction m generalizing pos ctrl history with
  | zero => rfl
  | succ m ih =>
    rcases history with _ | ⟨⟨response,wire⟩,tailWire⟩
    · rfl
    have atRoot : bank (rootDepth P C) = other (rootDepth P C) :=
      past _ (by rw [rootDepth_val]; simp)
    have sameRead : readRoot P C bank = readRoot P C other := by rw [readRoot,readRoot,atRoot]
    have sameTail (ctrl' : Q) (next : Context P m (pos+1) ctrl') :
        routeWalk P bank m (pos+1) ctrl' next tailWire =
          routeWalk P other m (pos+1) ctrl' next tailWire :=
      ih next tailWire (by omega) (fun i hi => past i (by simp only [List.length_cons]; omega))
    simp only [routeWalk,sameRead,sameTail]

theorem route_past (history : Transcript) (bank other : Bank)
    (past : ∀ i : Fin r, i.val < history.length → bank i = other i) :
    route P bank history = route P other history := by
  unfold route
  rw [routeWalk_past P (Context.initial P) history bank other le_rfl (by simpa using past)]

section PublicGate

open Matrix

local notation "W" => (Slot P r k p q)
local notation "GlobalSpace" => (Global P r k p q)

private def fill (a : Fin r) (spectators : Rest W a) : Bank :=
  fun i => if h : i = a then 0 else spectators ⟨i,h⟩

private def spectators (bank : Bank) (a : Fin r) : Rest W a :=
  fun i => bank i.1

private def align {a b : Fin r} (equal : a = b)
    (M : Matrix (Active (d := d) W a) (Active (d := d) W a) ℂ) :
    Matrix (Active (d := d) W b) (Active (d := d) W b) ℂ := equal ▸ M

private theorem align_gram {a b : Fin r} (equal : a = b)
    (M : Matrix (Active (d := d) W a) (Active (d := d) W a) ℂ) (unit : Mᴴ * M = 1) :
    (align P equal M)ᴴ * align P equal M = 1 := by
  subst b
  exact unit

/-- Select the next gate using the decoded sender-owned record and the
caller-provided public row. Invalid controls use the identity unitary. -/
def activePublic (history : Transcript) (row : Message) (a : Fin r) (other : Rest W a) :
    Matrix (Active (d := d) W a) (Active (d := d) W a) ℂ :=
  match route P (fill P a other) history with
  | none => 1
  | some n =>
    if same : depth P n = a then
      match decodeRow (location P r k p q n).width (location P r k p q n).pos row with
      | none => 1
      | some h => align P same (activeGate P r k p q n h)
    else 1

theorem activePublic_gram (history : Transcript) (row : Message) (a : Fin r) (other : Rest W a) :
    (activePublic P history row a other)ᴴ * activePublic P history row a other = 1 := by
  unfold activePublic
  split <;> try simp only [Matrix.conjTranspose_one,Matrix.one_mul]
  split <;> try simp only [Matrix.conjTranspose_one,Matrix.one_mul]
  split <;> try simp only [Matrix.conjTranspose_one,Matrix.one_mul]
  exact align_gram P _ _ (activeGate_gram P r k p q _ _)

/-- A fixed operation on the global quantum register. Its external inputs
are the completed public history and current public row only. -/
def publicGate (history : Transcript) (row : Message) : Matrix GlobalSpace GlobalSpace ℂ :=
  if room : history.length < r then
    let a : Fin r := ⟨history.length,room⟩
    CHVRoutedGate.routed W a (activePublic P history row a)
  else 1

private theorem matrixOne_eq {A : Type} (left right : DecidableEq A) :
    @OfNat.ofNat (Matrix A A ℂ) 1
        (@One.toOfNat1 (Matrix A A ℂ) (@Matrix.one A ℂ left inferInstance inferInstance)) =
      @OfNat.ofNat (Matrix A A ℂ) 1
        (@One.toOfNat1 (Matrix A A ℂ) (@Matrix.one A ℂ right inferInstance inferInstance)) :=
  congrArg (fun dec : DecidableEq A => @OfNat.ofNat (Matrix A A ℂ) 1
    (@One.toOfNat1 (Matrix A A ℂ) (@Matrix.one A ℂ dec inferInstance inferInstance))) (Subsingleton.elim _ _)

theorem publicGate_gram (history : Transcript) (row : Message) :
    (publicGate P (r := r) (k := k) (p := p) (q := q) history row)ᴴ *
      publicGate P (r := r) (k := k) (p := p) (q := q) history row = 1 := by
  unfold publicGate
  split
  · rename_i room
    let a : Fin r := ⟨history.length,room⟩
    have localGram (u : Rest W a) := activePublic_gram P history row a u
    convert CHVRoutedGate.gram (d := d) W a (activePublic P history row a)
      (fun u => (localGram u).trans (matrixOne_eq _ _)) using 1
    exact matrixOne_eq _ _
  · simp

theorem transcript_length {m pos : ℕ} {ctrl : Q} (walk : Walk P m k pos ctrl) :
    (transcript P walk).length = length P walk := by
  induction walk with
  | here => rfl
  | next _ _ _ _ _ _ _ _ _ _ ih => exact congrArg (·+1) ih

private theorem activePublic_matches (bank : Bank) (walk : Walk P r k p q)
    (encoded : Encoded P bank (Context.initial P) walk)
    (h : Bits (location P r k p q (visited P walk)).width) :
    activePublic P (transcript P walk) (encodeRow (location P r k p q (visited P walk)).pos h)
        (depth P (visited P walk)) (spectators P bank (depth P (visited P walk))) =
      activeGate P r k p q (visited P walk) h := by
  have sameDepth : (depth P (visited P walk)).val = (transcript P walk).length :=
    (visited_depth P walk).trans (transcript_length P walk).symm
  have past : ∀ i : Fin r, i.val < (transcript P walk).length →
      fill P (depth P (visited P walk)) (spectators P bank (depth P (visited P walk))) i = bank i := by
    intro i before
    have different : i ≠ depth P (visited P walk) := by
      intro equal
      subst i
      exact (Nat.ne_of_lt before) sameDepth
    simp only [fill,dite_eq_right different,spectators]
  unfold activePublic
  rw [route_past P _ _ bank past,route_encoded P bank walk encoded]
  simp only [dite_eq_left rfl,decodeRow_encodeRow,align]

/-- On a legally encoded history, the public operation agrees with the
literal native global gate for the recovered node on its entire fixed
spectator sector. -/
theorem publicGate_native_sector (bank : Bank) (walk : Walk P r k p q)
    (encoded : Encoded P bank (Context.initial P) walk)
    (h : Bits (location P r k p q (visited P walk)).width) :
    let n := visited P walk
    let a := depth P n
    let u := spectators P bank a
    publicGate P (transcript P walk) (encodeRow (location P r k p q n).pos h) * inject W a u =
      nativeGate P r k p q n h * inject W a u := by
  have sameDepth : (depth P (visited P walk)).val = (transcript P walk).length :=
    (visited_depth P walk).trans (transcript_length P walk).symm
  have room : (transcript P walk).length < r := sameDepth ▸ (depth P (visited P walk)).isLt
  dsimp only
  rw [publicGate,dite_eq_left room]
  have alignDepth : (⟨(transcript P walk).length,room⟩ : Fin r) = depth P (visited P walk) :=
    Fin.ext sameDepth.symm
  rw [alignDepth,CHVRoutedGate.on_sector,activePublic_matches P bank walk encoded h]
  exact (lift_inject W _ _ _).symm

/-- The public-only gate restricts to the actual native node workspace
on every inserted active state of an encoded reached history. -/
theorem publicGate_native_injection (bank : Bank) (walk : Walk P r k p q)
    (encoded : Encoded P bank (Context.initial P) walk)
    (h : Bits (location P r k p q (visited P walk)).width) :
    let n := visited P walk
    let u := spectators P bank (depth P n)
    publicGate P (transcript P walk) (encodeRow (location P r k p q n).pos h) *
      nativeInjection P r k p q n u =
      nativeInjection P r k p q n u * CHVFullSpaceNode.gate (nodeRows P n) h := by
  have sector := publicGate_native_sector P bank walk encoded h
  dsimp only at sector ⊢
  calc
    _ = nativeGate P r k p q (visited P walk) h *
        nativeInjection P r k p q (visited P walk) (spectators P bank (depth P (visited P walk))) := by
      simp only [nativeInjection,← Matrix.mul_assoc,sector]
    _ = _ := nativeGate_injection P r k p q _ h _

end PublicGate
end
end OwfCommit.CHVHistoryRouter
