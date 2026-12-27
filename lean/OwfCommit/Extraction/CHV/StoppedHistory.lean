import OwfCommit.Extraction.CHV.HistoryAdvance

/-! A completed row history produces a terminal coordinate rather than
a routing node. The final recorded tag is authenticated in the same way
as every earlier fine tag. -/
namespace OwfCommit.CHVStoppedHistory

open InteractiveHashing CHVGlobalPadding CHVHistoryRouter HeavyParentInstrument
open scoped Classical
noncomputable section

attribute [local instance] CHVGlobalPadding.nodeFintype
open private OwfCommit.CHVHistoryRouter.rootDepth from OwfCommit.Extraction.CHV.HistoryRouter

variable {Q : Type} {d : ℕ} (P : (pos w : ℕ) → Q → Bits w → Program (Option (Bool × Q)) d)
  {r k p : ℕ} {q : Q}

local notation "Bank₀" => CHVGlobalPadding.Bank (Slot P r k p q)
local notation "Context₀" => Context P (r := r) (k := k) (p := p) (q := q)

/-- A legal complete path includes a live fine report at every row,
including the last one. Its final control is ordinary classical data. -/
inductive Complete : (m pos : ℕ) → Q → Type
  | done (pos : ℕ) (ctrl : Q) : Complete 0 pos ctrl
  | next (m pos : ℕ) (ctrl : Q) (h : Bits (k+m)) (a : (P pos (k+m) ctrl h).Path)
      (b : Bool) (ctrl' : Q) (ok : (P pos (k+m) ctrl h).report a = some (b,ctrl'))
      (tail : Complete m (pos+1) ctrl') : Complete (m+1) pos ctrl

def Complete.typed {m pos : ℕ} {ctrl : Q} : Complete P (k := k) m pos ctrl → PublicTranscript m k
  | .done .. => ()
  | .next _ _ _ h _ b _ _ tail => ((h,b),tail.typed)

def Complete.final {m pos : ℕ} {ctrl : Q} : Complete P (k := k) m pos ctrl → Q
  | .done _ ctrl => ctrl
  | .next _ _ _ _ _ _ _ _ tail => tail.final

def Complete.encoded (bank : Bank₀) : {m pos : ℕ} → {ctrl : Q} →
    Context₀ m pos ctrl → Complete P (k := k) m pos ctrl → Prop
  | _, _, _, _, .done .. => True
  | _, _, _, C, .next _ _ _ h a _ _ ok tail =>
    (∃ i, bank (OwfCommit.CHVHistoryRouter.rootDepth P C) = recordWord P C ⟨h,a,i⟩) ∧
      encoded bank (C.next P h a ok) tail

private def afterReport {m pos : ℕ} {ctrl : Q} (C : Context₀ (m+1) pos ctrl)
    (h : Bits (k+m)) (a : (P pos (k+m) ctrl h).Path) (response : Message)
    (resume : (ctrl' : Q) → Context₀ m (pos+1) ctrl' → Option (PublicTranscript m k × Q))
    (out : Option (Bool × Q)) (ok : (P pos (k+m) ctrl h).report a = out) :
    Option (PublicTranscript (m+1) k × Q) :=
  match out with
  | none => none
  | some (b,ctrl') =>
    if response = [b] then (resume ctrl' (C.next P h a ok)).map (fun (tail,done) => (((h,b),tail),done))
    else none

private theorem afterReport_congr {m pos : ℕ} {ctrl : Q} (C : Context₀ (m+1) pos ctrl)
    (h : Bits (k+m)) (a : (P pos (k+m) ctrl h).Path) (response : Message)
    (resume : (ctrl' : Q) → Context₀ m (pos+1) ctrl' → Option (PublicTranscript m k × Q))
    {out : Option (Bool × Q)} (ok : (P pos (k+m) ctrl h).report a = out) :
    afterReport P C h a response resume ((P pos (k+m) ctrl h).report a) rfl =
      afterReport P C h a response resume out ok := by
  cases ok
  rfl

/-- A full decode consumes exactly the declared number of exchanges.
After the final report the empty remaining wire returns the reached control. -/
def decodeFrom (bank : Bank₀) : (m pos : ℕ) → (ctrl : Q) →
    Context₀ m pos ctrl → Transcript → Option (PublicTranscript m k × Q)
  | 0, _, ctrl, _, [] => some ((),ctrl)
  | 0, _, _, _, _ :: _ => none
  | _+1, _, _, _, [] => none
  | m+1, pos, ctrl, C, (response,wire) :: tailWire => do
    let ⟨h,a,_⟩ ← readRoot P C bank
    if wire = encodeRow pos h then
      afterReport P C h a response (fun ctrl' D => decodeFrom bank m (pos+1) ctrl' D tailWire)
        ((P pos (k+m) ctrl h).report a) rfl
    else none

theorem decodeFrom_zero (bank : Bank₀) (pos : ℕ) (ctrl : Q) (C : Context₀ 0 pos ctrl)
    (wire : Transcript) :
    decodeFrom P bank 0 pos ctrl C wire = some ((),ctrl) ↔ wire = [] := by
  cases wire with
  | nil => constructor <;> intro _ <;> rfl
  | cons => simp [decodeFrom]

/-- Decode a complete public transcript against the bank owned by the
sender, starting at the original selected coordinate. -/
def decode (bank : Bank₀) (wire : Transcript) : Option (PublicTranscript r k × Q) :=
  decodeFrom P bank r p q (Context.initial P) wire

theorem decodeFrom_encoded (bank : Bank₀) {m pos : ℕ} {ctrl : Q}
    (path : Complete P (k := k) m pos ctrl) (C : Context₀ m pos ctrl)
    (encoded : path.encoded P bank C) :
    decodeFrom P bank m pos ctrl C (encodeFrom pos (path.typed P)) = some (path.typed P,path.final P) := by
  induction path with
  | done => rfl
  | next m pos ctrl h a b ctrl' ok tail ih =>
    obtain ⟨⟨i,stored⟩,validTail⟩ := encoded
    have next := ih (C.next P h a ok) validTail
    simp only [decodeFrom,Complete.typed,Complete.final,encodeFrom,readRoot_encoded P C bank ⟨h,a,i⟩ stored,
      bind,Option.bind,ite_true]
    rw [afterReport_congr P C h a _ _ ok]
    simp only [afterReport,ite_true,next,Option.map_some]

theorem decodeFrom_sound (bank : Bank₀) {m pos : ℕ} {ctrl : Q}
    (C : Context₀ m pos ctrl) (wire : Transcript) (result : PublicTranscript m k × Q)
    (decoded : decodeFrom P bank m pos ctrl C wire = some result) :
    ∃ path : Complete P (k := k) m pos ctrl,
      path.encoded P bank C ∧ encodeFrom pos (path.typed P) = wire ∧ (path.typed P,path.final P) = result := by
  induction m generalizing pos ctrl wire with
  | zero =>
    cases wire with
    | nil =>
      have resultEq : ((),ctrl) = result := Option.some.inj decoded
      exact ⟨.done pos ctrl,trivial,rfl,resultEq⟩
    | cons => exact nomatch decoded
  | succ m ih =>
    rcases wire with _ | ⟨⟨response,headWire⟩,tailWire⟩
    · exact nomatch decoded
    cases stored : readRoot P C bank with
    | none => simp [decodeFrom,stored,bind,Option.bind] at decoded
    | some record =>
      obtain ⟨h,a,i⟩ := record
      by_cases rightRow : headWire = encodeRow pos h
      · simp only [decodeFrom,stored,bind,Option.bind,rightRow,ite_true] at decoded
        cases report : (P pos (k+m) ctrl h).report a with
        | none =>
          rw [afterReport_congr P C h a _ _ report] at decoded
          exact nomatch decoded
        | some out =>
          obtain ⟨b,ctrl'⟩ := out
          rw [afterReport_congr P C h a _ _ report] at decoded
          by_cases rightResponse : response = [b]
          · simp only [afterReport,rightResponse,ite_true] at decoded
            obtain ⟨tail,ran,same⟩ := Option.map_eq_some_iff.mp decoded
            obtain ⟨path,encoded,written,rfl⟩ := ih (C.next P h a report) tailWire tail ran
            exact ⟨.next m pos ctrl h a b ctrl' report path,⟨⟨i,readRoot_some P C bank ⟨h,a,i⟩ stored⟩,encoded⟩,
              by simp only [Complete.typed,encodeFrom,rightResponse,rightRow,written],same⟩
          · simp [afterReport,rightResponse] at decoded
      · simp [decodeFrom,stored,bind,Option.bind,rightRow] at decoded

local notation "initial" => (Context.initial P (r := r) (k := k) (p := p) (q := q))

theorem decode_some_iff (bank : Bank₀) (wire : Transcript) (result : PublicTranscript r k × Q) :
    decode P bank wire = some result ↔ ∃ path : Complete P (k := k) r p q,
      path.encoded P bank initial ∧ encodeFrom p (path.typed P) = wire ∧ (path.typed P,path.final P) = result := by
  constructor
  · exact decodeFrom_sound P bank initial wire result
  · rintro ⟨path,encoded,rfl,rfl⟩
    exact decodeFrom_encoded P bank path initial encoded

theorem decode_none_iff (bank : Bank₀) (wire : Transcript) :
    decode P bank wire = none ↔ ¬ ∃ path : Complete P (k := k) r p q,
      path.encoded P bank initial ∧ encodeFrom p (path.typed P) = wire := by
  constructor
  · rintro dead ⟨path,encoded,rfl⟩
    have live := decodeFrom_encoded P bank path initial encoded
    change decodeFrom P bank r p q initial _ = none at dead
    rw [live] at dead
    contradiction
  · intro bad
    cases value : decode P bank wire with
    | none => rfl
    | some result =>
      obtain ⟨path,encoded,written,_⟩ := (decode_some_iff P bank wire result).mp value
      exact (bad ⟨path,encoded,written⟩).elim

section LastWrite

open CHVHistoryAdvance

/-- Attach a complete tail to a legal native walk. The tail may be the
single report of the final row. -/
def Complete.appendFromWalk : {m w pos : ℕ} → {ctrl : Q} →
    (walk : Walk P m w pos ctrl) →
    Complete P (k := w) (remaining P walk) (position P walk) (reached P walk) →
    Complete P (k := w) m pos ctrl
  | _, _, _, _, .here .., tail => tail
  | _, _, _, _, .next m _ pos ctrl h a b ctrl' ok walk, tail =>
    .next m pos ctrl h a b ctrl' ok (appendFromWalk walk tail)

theorem Complete.append_wire {m pos : ℕ} {ctrl : Q} (walk : Walk P m k pos ctrl)
    (tail : Complete P (k := k) (remaining P walk) (position P walk) (reached P walk)) :
    encodeFrom pos ((Complete.appendFromWalk P walk tail).typed P) =
      transcript P walk ++ encodeFrom (position P walk) (tail.typed P) := by
  induction walk with
  | here => rfl
  | next _ _ _ _ _ _ _ _ _ walk ih =>
    rw [Complete.appendFromWalk,Complete.typed,encodeFrom,transcript,List.cons_append]
    exact congrArg (List.cons _) (ih tail)

theorem Complete.append_encoded (bank : Bank₀) {m pos : ℕ} {ctrl : Q}
    (walk : Walk P m k pos ctrl) (C : Context₀ m pos ctrl)
    (tail : Complete P (k := k) (remaining P walk) (position P walk) (reached P walk))
    (old : Encoded P bank C walk)
    (fresh : tail.encoded P bank (after P C walk)) :
    (Complete.appendFromWalk P walk tail).encoded P bank C := by
  induction walk with
  | here => exact fresh
  | next m k pos ctrl h a b ctrl' ok walk ih =>
    obtain ⟨stored,oldTail⟩ := old
    exact ⟨stored,ih bank (C.next P h a ok) tail oldTail fresh⟩

/-- A final stored report completes a transcript without creating a
fictitious remaining node. -/
def finalPath {m pos : ℕ} {ctrl : Q} :
    (step : Step P (k := k) m pos ctrl) → step.successor P = none → Complete P (k := k) m pos ctrl
  | .row 0 pos ctrl h a _ b ctrl' ok, _ => .next 0 pos ctrl h a b ctrl' ok (.done (pos+1) ctrl')
  | .row (_+1) _ _ _ _ _ _ _ _, impossible => nomatch impossible

theorem finalPath_encoded (bank : Bank₀) {m pos : ℕ} {ctrl : Q}
    (C : Context₀ m pos ctrl) (step : Step P (k := k) m pos ctrl) (last : step.successor P = none) :
    (finalPath P step last).encoded P (step.write P C bank) C := by
  cases step with
  | row m pos ctrl h a i b ctrl' report =>
    cases m with
    | zero => exact ⟨⟨i,Step.write_here P C (.row 0 pos ctrl h a i b ctrl' report) bank⟩,trivial⟩
    | succ => exact nomatch last

theorem decode_written_terminal (bank : Bank₀) (walk : Walk P r k p q)
    (step : Step P (k := k) (remaining P walk) (position P walk) (reached P walk))
    (last : step.successor P = none) (encoded : Encoded P bank initial walk) :
    let C := after P initial walk
    let tail := finalPath P step last
    let full := Complete.appendFromWalk P walk tail
    decode P (step.write P C bank) (transcript P walk ++ encodeFrom (position P walk) (tail.typed P)) =
      some (full.typed P,full.final P) := by
  let post := step.write P (after P initial walk) bank
  let tail := finalPath P step last
  let full := Complete.appendFromWalk P walk tail
  have same := routeWalk_past P initial (transcript P walk) post bank le_rfl
    (fun i before => earlier_unchanged P bank walk step i (by
      simpa only [Nat.sub_self,Nat.zero_add,transcript_length] using before))
  have old : Encoded P post initial walk :=
    (routeWalk_sound P post initial _ walk (same.trans (routeWalk_encoded P bank walk initial encoded))).2
  have ready : full.encoded P post initial :=
    Complete.append_encoded P post walk initial tail old (finalPath_encoded P bank _ step last)
  change decode P post (transcript P walk ++ encodeFrom (position P walk) (tail.typed P)) =
    some (full.typed P,full.final P)
  rw [← Complete.append_wire P walk tail]
  exact decodeFrom_encoded P post full initial ready

end LastWrite

section Native

open OperationalPooledCHV PublicHashKey CHVPrefixExecution
set_option quotPrecheck false
attribute [local irreducible] ProtocolGrid.schedule

variable {D : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily D}
  {n : ℕ} {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  (pick : Pick X) {ctrl : Coord X}

local notation "rows₀" => TreeSourceExtraction.pivots n (D n)
local notation "width₀" => ThresholdParameters.output n 0
local notation "P₀" => selectedRows X c j pick

/-- Package a complete prefix at the actual last pivot for the original
CHV honest-tail and terminal routines. -/
def fullStop (decoded : PublicTranscript rows₀ width₀ × Coord X) : CHVQueryStrategy.Stop X :=
  ⟨⟨rows₀,Nat.lt_succ_self _⟩,by simpa only [Nat.sub_self,Nat.add_zero] using decoded⟩

@[simp] theorem fullStop_pivot (decoded : PublicTranscript rows₀ width₀ × Coord X) :
    (fullStop X decoded).1.val = rows₀ := rfl

def decodeStop (bank : Bank (Slot P₀ rows₀ width₀ 0 ctrl)) (wire : Transcript) :
    Option (CHVQueryStrategy.Stop X) :=
  (decode P₀ bank wire).map (fullStop X)

theorem decodeStop_some_iff (bank : Bank (Slot P₀ rows₀ width₀ 0 ctrl))
    (wire : Transcript) (stop : CHVQueryStrategy.Stop X) :
    decodeStop X c j pick bank wire = some stop ↔
      ∃ path : Complete P₀ (k := width₀) rows₀ 0 ctrl,
        path.encoded P₀ bank (Context.initial P₀) ∧ encodeFrom 0 (path.typed P₀) = wire ∧
          fullStop X (path.typed P₀,path.final P₀) = stop := by
  unfold decodeStop
  constructor
  · intro decoded
    obtain ⟨result,success,rfl⟩ := Option.map_eq_some_iff.mp decoded
    obtain ⟨path,encoded,written,rfl⟩ := (decode_some_iff P₀ bank wire result).mp success
    exact ⟨path,encoded,written,rfl⟩
  · rintro ⟨path,encoded,written,rfl⟩
    apply Option.map_eq_some_iff.mpr
    exact ⟨_,(decode_some_iff P₀ bank wire _).mpr ⟨path,encoded,written,rfl⟩,rfl⟩

end Native

end
end OwfCommit.CHVStoppedHistory
