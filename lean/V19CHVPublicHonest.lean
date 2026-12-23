import V19CHVHistoryEffect
import V19CHVPrefixStep
import V19CHVNativeSchedule
import V19CHVLeafScore
import V19CHVUniformTarget

/-! The honest receiver samples the triangular row and reads the ordinary
response bit of the same public sender gate used by the CHV rewind. -/
namespace OwfCommit.V19CHVPublicHonest

open ClassicalInteraction InteractiveHashing Matrix SourceRootReadout V19HeavyParentInstrument ProverInstruments
open SourceStopExecution V19RecorderInstrument
open V19CHVGlobalPadding V19CHVHistoryRouter V19CHVExecutionPrefix V19CHVHistoryAdvance
open V19CHVFullSpaceNode V19CHVRetainedTag V19CHVBranchTransport V19CHVPublicHistoryTrace
open V19CHVPublicFineRead V19CHVAbsorbingHistory V19CHVContinuationStep V19CHVHistoryEffect
open V19CHVStoppedHistory V19CHVScheduleComparison
open scoped Classical
noncomputable section

attribute [local instance] nodeFintype
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19CHVPublicOutcomeSum.sum_injection from V19CHVPublicOutcomeSum
open private OwfCommit.V19CHVHistoryEffect.pull_vanishes OwfCommit.V19CHVHistoryEffect.sum_vanishes
  from V19CHVHistoryEffect
open private OwfCommit.V19CHVPrefixStep.workspaceAt OwfCommit.V19CHVPrefixStep.workspaceAt_refl
  OwfCommit.V19CHVPrefixStep.postBank_here from V19CHVPrefixStep

variable {d : ℕ} {Q : Type} (P : (pos w : ℕ) → Q → Bits w → Program (Option (Bool × Q)) d)
  {r k p : ℕ} {q : Q}

local notation "W" => Slot P r k p q
local notation "G" => Global P r k p q
local notation "B" => Bank W
local notation "M" => Matrix G G ℂ
local notation "Top" => Prefix P r k p q

def appendRow (p : ℕ) {w : ℕ} (H : Transcript) (h : Bits w) (b : Bool) : Transcript :=
  H ++ [([b],encodeRow (p+H.length) h)]

@[simp] theorem appendRow_length {w : ℕ} (H : Transcript) (h : Bits w) (b : Bool) :
    (appendRow p H h b).length = H.length+1 := by simp [appendRow]

/-- The honest response reads the fixed binary projector after the
ordinary forward query on the selected row. -/
def rowKraus {w : ℕ} (H : Transcript) (h : Bits w) (b : Bool) : M :=
  V19CHVPublicResponse.read P H b * publicGate P H (encodeRow (p+H.length) h)

private theorem row_keeps {w : ℕ} (H : Transcript) (h : Bits w) (b : Bool)
    (a : Fin r) (v : W a) (old : a.val < H.length) : Sectorwise (tagged P a v) (rowKraus P H h b) :=
  (binaryRead_sectorwise P H b a v).mul (publicGate_sectorwise P H _ a v old)

variable (T : PublicTranscript r k × Q → Operator d)

def effect : ℕ → Transcript → M
  | 0, H => terminal P T H
  | m+1, H => ∑ h : Bits (k+m), ((PMF.uniformOfFintype (Bits (k+m))) h).toReal •
    ∑ b : Bool, V19CHVPublicSchedule.pullback (rowKraus P H h b) (effect m (appendRow p H h b))

private theorem effect_keeps (m : ℕ) (H : Transcript) (a : Fin r) (v : W a) (old : a.val < H.length) :
    Sectorwise (tagged P a v) (effect P T m H) := by
  induction m generalizing H with
  | zero => exact terminal_keeps P T H a v
  | succ m ih =>
    unfold effect
    apply Sectorwise.sum
    intro h _
    apply Sectorwise.smul
    apply Sectorwise.sum
    intro b _
    exact ((row_keeps P H h b a v old).adjoint.mul (ih _ (by rw [appendRow_length]; omega))).mul
      (row_keeps P H h b a v old)

private theorem effect_rejects (bank : B) (fixed : ℕ) (m : ℕ) (H : Transcript) (old : fixed ≤ H.length)
    (reject : ∀ (suffix : Transcript) (b : B), (∀ a : Fin r, a.val < fixed → b a = bank a) →
      decode P b (H ++ suffix) = none) : Vanishes P bank fixed (effect P T m H) := by
  induction m generalizing H with
  | zero =>
    intro x y hx _
    have no := reject [] x.2 hx
    rw [List.append_nil] at no
    simp [effect,terminal,Matrix.blockDiagonal_apply,no]
  | succ m ih =>
    unfold effect
    apply OwfCommit.V19CHVHistoryEffect.sum_vanishes P
    intro h x y hx hy
    rw [Matrix.smul_apply]
    refine smul_eq_zero_of_right _ ((OwfCommit.V19CHVHistoryEffect.sum_vanishes P (fun b => ?_)) x y hx hy)
    apply OwfCommit.V19CHVHistoryEffect.pull_vanishes P
    · exact fun a ha v => row_keeps P H h b a v (lt_of_lt_of_le ha old)
    · apply ih _ (by rw [appendRow_length]; omega)
      intro suffix b₁ same
      simpa only [appendRow,List.append_assoc,List.singleton_append] using
        reject (([b],encodeRow (p+H.length) h) :: suffix) b₁ same

omit T in
private theorem row_trace {site : Site Q} (bank : B) (walk : Walk P r k p q)
    (encoded : Encoded P bank (Context.initial P) walk) (blank : bank (depth P (visited P walk)) = 0)
    (same : location P r k p q (visited P walk) = site)
    (h : Bits site.width) (b : Bool) (E : M) (ρ : Operator d)
    (keep : ∀ v, Sectorwise (tagged P (depth P (visited P walk)) v) E) :
    let n := visited P walk
    let L := P site.pos site.width site.coord
    (E * embed (rowKraus P (transcript P walk) h b) (embed (bankInjection P bank) ρ)).trace =
      ∑ s : Workspace L, if binary L s = b then
        let A := (gate L h * initRegister L).submatrix (fun i => basis L i s) id
        (E * embed (bankInjection P (postBank P bank n (OwfCommit.V19CHVPrefixStep.workspaceAt P n same s)))
          (embed A ρ)).trace else 0 := by
  subst site
  let n := visited P walk
  let L := nodeRows P n
  let a := depth P n
  let H := transcript P walk
  let J := bankInjection P bank
  let I := nativeInjection P r k p q n (fun t => bank t.1)
  let K : M := rowKraus P H h b
  let D (v : W a) := tagRead P a v * K
  change (E * embed K (embed J ρ)).trace = _
  have tags (word : W a) :
      (fun x : G => @decide (x.2 a = word) (Classical.propDecidable _)) = tagged P a word := by
    funext x
    unfold tagged
    exact congrArg (fun u => @decide (x.2 a = word) u) (Subsingleton.elim _ _)
  have stable (word : W a) :
      Sectorwise (fun x : G => @decide (x.2 a = word) (Classical.propDecidable _)) E :=
    (tags word).symm ▸ keep word
  have refin : (∑ v, (E * embed (D v) (embed J ρ)).trace) = (E * embed K (embed J ρ)).trace := by
    change (∑ v, (E * (D v * embed J ρ * (D v)ᴴ)).trace) = (E * (K * embed J ρ * Kᴴ)).trace
    rw [← refine_output_trace (fun x : G => x.2 a) K E (embed J ρ) stable]
    apply Finset.sum_congr rfl
    intro v _
    rw [tags v,tag_projector]
  rw [← refin]
  have base : J = I * initRegister L := by
    exact (occupied_bank P n bank none (by simpa using blank)).symm
  have fwd : publicGate P H (encodeRow (p+H.length) h) * I = I * gate L h := by
    rw [← (V19CHVPublicInstrument.routed_coordinates P walk).1]
    exact publicGate_native_injection P bank walk encoded h
  have response : V19CHVPublicResponse.read P H b * I = I * binaryProjector L b :=
    V19CHVPublicResponse.read_injection P bank walk encoded b
  have trans (v : W a) : D v * J = tagRead P a v * I * (binaryProjector L b * (gate L h * initRegister L)) := by
    change (tagRead P a v * (V19CHVPublicResponse.read P H b * publicGate P H (encodeRow (p+H.length) h))) * J = _
    rw [base]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (publicGate P _ _),fwd]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V19CHVPublicResponse.read P _ _),response]
    simp only [Matrix.mul_assoc]
  let f (v : W a) := (E * embed (D v) (embed J ρ)).trace
  change (∑ v, f v) = _
  rw [OwfCommit.V19CHVPublicOutcomeSum.sum_injection (slotEmbedding P r k p q n) f (by
    intro v unused
    dsimp only [f]
    rw [embed_embed,trans,V19CHVPublicOutcomeSum.unused_read P bank walk v unused]
    simp only [Matrix.zero_mul,embed,Matrix.mul_zero,Matrix.trace_zero])]
  apply Finset.sum_congr rfl
  intro s _
  dsimp only [f]
  rw [embed_embed,trans,tag_injection P bank walk]
  simp only [OwfCommit.V19CHVPrefixStep.workspaceAt_refl]
  change _ = if binary L s = b then
    (E * embed (bankInjection P (postBank P bank n s))
      (embed ((gate L h * initRegister L).submatrix (fun i => basis L i s) id) ρ)).trace else 0
  rw [Matrix.mul_assoc I,← Matrix.mul_assoc (select L s),V19CHVBitRefinement.fine_binary]
  by_cases hit : binary L s = b
  · simp only [hit,ite_true]
    rw [← factor_select L s (gate L h * initRegister L),← Matrix.mul_assoc I]
    change (E * embed (occupied P n (fun t => bank t.1) s * _) ρ).trace = _
    rw [occupied_postBank,embed_embed]
  · simp only [hit,ite_false,Matrix.zero_mul,Matrix.mul_zero,embed,Matrix.trace_zero]

omit T in
private theorem typed_row_trace {m pos : ℕ} {ctrl : Q} (bank : B) (t : Top (m+1) pos ctrl)
    (stored : Stored P bank t) (blank : BlankFrom P bank (wire P t).length)
    (h : Bits (k+m)) (b : Bool) (E : M) (ρ : Operator d)
    (keep : ∀ v, Sectorwise (tagged P (depth P ((context P t).node (.inl ()))) v) E) :
    let L := P pos (k+m) ctrl
    (E * embed (rowKraus P (wire P t) h b) (embed (bankInjection P bank) ρ)).trace =
      ∑ s : Workspace L, if binary L s = b then
        let A := (gate L h * initRegister L).submatrix (fun i => basis L i s) id
        (E * embed (bankInjection P (V19CHVPrefixStep.writeTag P bank t s)) (embed A ρ)).trace else 0 := by
  have encoded := extend_encoded P bank t (.here m k pos ctrl) stored trivial
  have fresh : bank (depth P (visited P (here P t))) = 0 := by
    rw [here_node]
    exact blank _ (here_depth P t).ge
  have stable := (congrArg (fun n : Node P r k p q => ∀ v, Sectorwise (tagged P (depth P n) v) E)
    (here_node P t)).mpr keep
  simpa only [here_wire,OwfCommit.V19CHVPrefixStep.postBank_here] using
    row_trace P bank (here P t) encoded fresh (here_site P t) h b E ρ stable

private theorem rejected_report {m pos : ℕ} {ctrl : Q} (bank : B) (t : Top (m+1) pos ctrl)
    (stored : Stored P bank t) (h : Bits (k+m)) (a : (P pos (k+m) ctrl h).Path)
    (i : Fin ((P pos (k+m) ctrl h).instrument.rank a)) (b : Bool)
    (bad : (P pos (k+m) ctrl h).report a = none) :
    let post := put P bank t ⟨h,a,i⟩
    (bankInjection P post)ᴴ * effect P T m (appendRow p (wire P t) h b) * bankInjection P post = (0 : Operator d) := by
  let post := put P bank t ⟨h,a,i⟩
  let dep := depth P ((context P t).node (.inl ()))
  apply compression_zero P post ((wire P t).length+1)
  apply effect_rejects P T post _ m _ (by rw [appendRow_length])
  intro suffix other fixed
  have stored' : Stored P other t := by
    apply stored_past P bank other t stored
    intro j hj
    have ne : j ≠ dep := by
      rintro rfl
      exact (Nat.lt_irrefl _ (by simpa only [dep,here_depth] using hj))
    exact (fixed j (by omega)).trans (Function.update_of_ne ne _ _)
  have readTag : readRoot P (context P t) other = some ⟨h,a,i⟩ := by
    apply readRoot_encoded
    exact (fixed dep (by simp only [dep,here_depth]; omega)).trans (Function.update_self _ _ _)
  rw [appendRow,List.append_assoc,decoded P other t stored',← (length_eq P t).2,List.singleton_append]
  suffices V19CHVStoppedHistory.decodeFrom P other (m+1) pos ctrl (context P t) (([b],encodeRow pos h) :: suffix) = none by
    rw [this,Option.map_none]
  apply V19CHVLeafScore.decodeFrom_bad_exchange
  rintro ⟨rec,bit,next,got,_,_,ok⟩
  rw [readTag] at got
  cases Option.some.inj got
  rw [bad] at ok
  exact nomatch ok

omit T in
/-- Plain native interactive hashing draws a fresh row uniformly and
uses the native prompt/reply instrument, including its native abort. -/
def nativeScore : (m k pos : ℕ) → Q → (PublicTranscript m k × Q → Operator d) → Operator d → ℂ
  | 0, _, _, q, T, ρ => (T ((),q) * ρ).trace
  | m+1, k, pos, q, T, ρ =>
    ∑ h : Bits (k+m), ((PMF.uniformOfFintype (Bits (k+m))) h).toReal •
      ∑ a : (P pos (k+m) q h).Path,
        ((P pos (k+m) q h).report a).elim 0 fun (b,q') =>
          ∑ i : Fin ((P pos (k+m) q h).instrument.rank a),
            nativeScore m k (pos+1) q' (fun (tail,done) => T (((h,b),tail),done))
              (embed ((P pos (k+m) q h).instrument.kraus a i) ρ)

omit T in
private theorem nativeScore_zero (m k pos : ℕ) (ctrl : Q) (T : PublicTranscript m k × Q → Operator d) :
    nativeScore P m k pos ctrl T 0 = 0 := by
  induction m generalizing pos ctrl with
  | zero => simp [nativeScore]
  | succ m ih =>
    unfold nativeScore
    apply Finset.sum_eq_zero
    intro h _
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => ?_)
    rcases (P pos (k+m) ctrl h).report a with _ | ⟨b,next⟩
    · rfl
    · simp only [Option.elim_some,embed,Matrix.mul_zero,Matrix.zero_mul,ih,Finset.sum_const_zero]

private def prefixTest {m pos : ℕ} {ctrl : Q} (t : Top m pos ctrl) : PublicTranscript m k × Q → Operator d :=
  fun (tail,done) => T (joinTyped P t tail,done)

private theorem from_prefix (m : ℕ) {pos : ℕ} {ctrl : Q} (bank : B) (t : Top m pos ctrl) (ρ : Operator d)
    (stored : Stored P bank t) (blank : BlankFrom P bank (wire P t).length) :
    (effect P T m (wire P t) * embed (bankInjection P bank) ρ).trace =
      nativeScore P m k pos ctrl (prefixTest P T t) ρ := by
  induction m generalizing pos ctrl bank ρ with
  | zero =>
    rw [trace_embed]
    change (((bankInjection P bank)ᴴ * terminal P T (wire P t) * bankInjection P bank) * ρ).trace = _
    have hit := decoded P bank t stored []
    simp only [List.append_nil,V19CHVStoppedHistory.decodeFrom,Option.map_some] at hit
    rw [terminal_insert,hit]
    rfl
  | succ m ih =>
    rw [effect,nativeScore]
    simp only [Matrix.sum_mul,Matrix.smul_mul,Matrix.trace_sum,Matrix.trace_smul,
      V19CHVPublicSchedule.pullback_trace]
    apply Finset.sum_congr rfl
    intro h _
    congr 1
    let L := P pos (k+m) ctrl
    let A (s : Workspace L) := (gate L h * initRegister L).submatrix (fun i => basis L i s) id
    let value (b : Bool) (s : Workspace L) := (effect P T m (appendRow p (wire P t) h b) *
      embed (bankInjection P (V19CHVPrefixStep.writeTag P bank t s)) (embed (A s) ρ)).trace
    have row (b : Bool) := typed_row_trace P bank t stored blank h b (effect P T m (appendRow p (wire P t) h b)) ρ
      (fun v => effect_keeps P T _ _ _ v (by rw [appendRow_length,here_depth]; omega))
    calc
      _ = ∑ b : Bool, ∑ s : Workspace L, if binary L s = b then value b s else 0 :=
        Finset.sum_congr rfl (fun b _ => row b)
      _ = ∑ s : Workspace L, value (binary L s) s := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        simp only [Fintype.sum_bool]
        cases binary L s <;> simp
      _ = _ := by
        rw [Fintype.sum_option,Fintype.sum_sigma]
        have blankSlice : A none = 0 := by
          ext i j : 1
          exact initializedEntry L h i j none
        have blankValue : value (binary L none) none = 0 := by
          simp only [value,blankSlice,embed,Matrix.zero_mul,Matrix.mul_zero,Matrix.trace_zero]
        rw [blankValue,zero_add,Finset.sum_eq_single h]
        · rw [Fintype.sum_sigma]
          apply Finset.sum_congr rfl
          intro a _
          have current (i : Fin ((L h).instrument.rank a)) : A (some ⟨h,a,i⟩) = (L h).instrument.kraus a i := by
            ext x z : 1
            exact initializedEntry L h x z (some ⟨a,i⟩)
          cases ok : (L h).report a with
          | none =>
            apply Finset.sum_eq_zero
            intro i _
            dsimp only [value]
            rw [trace_embed]
            change (((bankInjection P (put P bank t ⟨h,a,i⟩))ᴴ * _ *
              bankInjection P (put P bank t ⟨h,a,i⟩)) * _).trace = 0
            rw [rejected_report P T bank t stored h a i _ ok,Matrix.zero_mul,Matrix.trace_zero]
          | some out =>
            obtain ⟨b,next⟩ := out
            apply Finset.sum_congr rfl
            intro i _
            let u := t.snoc h a i b next ok
            let post := put P bank t ⟨h,a,i⟩
            have valid : Stored P post u := put_stored P bank t h a i b next ok stored
            have empty : BlankFrom P post (wire P u).length := by
              simpa only [u,wire,List.length_append,List.length_cons,List.length_nil,Nat.zero_add] using
                put_blank P bank t ⟨h,a,i⟩ blank
            have pub : wire P u = appendRow p (wire P t) h b := by
              simp only [u,wire,appendRow,← (length_eq P t).2]
            have rightBit : binary L (some ⟨h,a,i⟩) = b := by
              change (((L h).report a).map Prod.fst).getD false = b
              simp only [ok,Option.map_some,Option.getD_some]
            dsimp only [value]
            rw [rightBit,current,← pub]
            exact ih post u _ valid empty
        · intro g _ foreign
          rw [Fintype.sum_sigma]
          apply Finset.sum_eq_zero
          intro a _
          apply Finset.sum_eq_zero
          intro i _
          have dead : A (some ⟨g,a,i⟩) = 0 := by
            ext x z : 1
            exact initializedForeign L h g foreign x z ⟨a,i⟩
          simp only [value,dead,embed,Matrix.zero_mul,Matrix.mul_zero,Matrix.trace_zero]
        · simp

/-- Starting with a blank bank, the same public sender gate and response
readout implement plain honest IH on every row and at the typed output. -/
theorem score_eq (ρ : Operator d) :
    (effect P (p := p) (q := q) T r [] * embed (bankInjection P (fun _ => 0)) ρ).trace =
      nativeScore P r k p q T ρ :=
  from_prefix P T r (fun _ => 0) (.start : Top r p q) ρ trivial (fun _ _ => rfl)

section Program

open V19CHVNativeSchedule
open private OwfCommit.V19CHVIdealStrategy.prepend from V19CHVIdealStrategy
open private OwfCommit.V19CHVNativeSchedule.operatorScore OwfCommit.V19CHVNativeSchedule.scoreBranches
  OwfCommit.V19CHVNativeSchedule.operatorScore_continueWith OwfCommit.V19CHVNativeSchedule.operatorScore_pure
  OwfCommit.V19CHVNativeSchedule.operatorScore_prepend OwfCommit.V19CHVNativeSchedule.operatorScore_eq_score
  OwfCommit.V19CHVNativeSchedule.unitReference_injective from V19CHVNativeSchedule

omit T in
def nativeProgram : (m k pos : ℕ) → Q → Program (Option (PublicTranscript m k × Q)) d
  | 0, _, _, q => Program.pure (some ((),q)) d
  | m+1, k, pos, q => (Program.draw (PMF.uniformOfFintype (Bits (k+m))) d).continueWith fun h =>
    (P pos (k+m) q h).continueWith fun
      | none => Program.pure none d
      | some (b,q') => OwfCommit.V19CHVIdealStrategy.prepend h b (nativeProgram m k (pos+1) q')

private def traceScore (E : Operator d) : Operator d →ₗ[ℂ] ℂ :=
  Matrix.traceLinearMap (n := Fin d) (R := ℂ) (α := ℂ) ∘ₗ LinearMap.mulLeft ℂ E

private theorem op_smul {X : Type} (L : Program X d) (f : X → Operator d →ₗ[ℂ] ℂ)
    (a : ℝ) (ρ : Operator d) :
    OwfCommit.V19CHVNativeSchedule.operatorScore L f (a • ρ) =
      a • OwfCommit.V19CHVNativeSchedule.operatorScore L f ρ := by
  simp only [OwfCommit.V19CHVNativeSchedule.operatorScore,branchOperator,Matrix.mul_smul,
    Matrix.smul_mul,← Finset.smul_sum,LinearMap.map_smul_of_tower]

private theorem op_sum {X I : Type} [Fintype I] (L : Program X d) (f : X → Operator d →ₗ[ℂ] ℂ)
    (ρ : I → Operator d) :
    OwfCommit.V19CHVNativeSchedule.operatorScore L f (∑ i, ρ i) =
      ∑ i, OwfCommit.V19CHVNativeSchedule.operatorScore L f (ρ i) := by
  unfold OwfCommit.V19CHVNativeSchedule.operatorScore
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [branchOperator,Matrix.mul_sum,Matrix.sum_mul,map_sum]
  exact Finset.sum_comm

private theorem op_draw {A X : Type} [Fintype A] (μ : PMF A) (next : A → Program X d)
    (f : X → Operator d →ₗ[ℂ] ℂ) (ρ : Operator d) :
    OwfCommit.V19CHVNativeSchedule.operatorScore ((Program.draw μ d).continueWith next) f ρ =
      ∑ h : A, (μ h).toReal • OwfCommit.V19CHVNativeSchedule.operatorScore (next h) f ρ := by
  rw [OwfCommit.V19CHVNativeSchedule.operatorScore_continueWith]
  change (∑ h : A, OwfCommit.V19CHVNativeSchedule.operatorScore (next h) f
    (branchOperator (Program.draw μ d).instrument h ρ)) = _
  apply Finset.sum_congr rfl
  intro h _
  have same : branchOperator (Program.draw μ d).instrument h ρ = (μ h).toReal • ρ := by
    apply OwfCommit.V19CHVNativeSchedule.unitReference_injective
    rw [← unitReference_branch]
    exact InstrumentComposition.sample_branch μ h (unitReference ρ)
  rw [same,op_smul]

omit T in
private theorem nativeScore_operator (m k pos : ℕ) (ctrl : Q)
    (T : PublicTranscript m k × Q → Operator d) (ρ : Operator d) :
    nativeScore P m k pos ctrl T ρ = OwfCommit.V19CHVNativeSchedule.operatorScore
      (nativeProgram P m k pos ctrl) (Option.elim · 0 (fun out => traceScore (T out))) ρ := by
  induction m generalizing pos ctrl ρ with
  | zero =>
    rw [nativeProgram,OwfCommit.V19CHVNativeSchedule.operatorScore_pure]
    rfl
  | succ m ih =>
    rw [nativeScore,nativeProgram,op_draw]
    apply Finset.sum_congr rfl
    intro h _
    congr 1
    rw [OwfCommit.V19CHVNativeSchedule.operatorScore_continueWith]
    unfold OwfCommit.V19CHVNativeSchedule.scoreBranches
    apply Finset.sum_congr rfl
    intro a _
    cases report : (P pos (k+m) ctrl h).report a with
    | none =>
      change 0 = OwfCommit.V19CHVNativeSchedule.operatorScore (Program.pure none d) _ _
      rw [OwfCommit.V19CHVNativeSchedule.operatorScore_pure]
      rfl
    | some x =>
      obtain ⟨b,q'⟩ := x
      change _ = OwfCommit.V19CHVNativeSchedule.operatorScore
        (OwfCommit.V19CHVIdealStrategy.prepend h b (nativeProgram P m k (pos+1) q')) _ _
      rw [OwfCommit.V19CHVNativeSchedule.operatorScore_prepend]
      change _ = OwfCommit.V19CHVNativeSchedule.operatorScore (nativeProgram P m k (pos+1) q') _
        (∑ i, embed ((P pos (k+m) ctrl h).instrument.kraus a i) ρ)
      rw [op_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact ih (pos+1) q' (fun (tail,done) => T (((h,b),tail),done)) _

theorem score_program_eq (ρ : Operator d) (f : Test (Option (PublicTranscript r k × Q)) d 1)
    (abort : f none = 0) (test : ∀ out σ, f (some out) (unitReference σ) = (T out * σ).trace) :
    (effect P (p := p) (q := q) T r [] * embed (bankInjection P (fun _ => 0)) ρ).trace =
      score (nativeProgram P r k p q) f (unitReference ρ) := by
  rw [score_eq,nativeScore_operator]
  have eq : (fun out => traceScore (T out)) = nativeTest f := by
    funext out
    ext σ : 1
    exact (test out σ).symm
  rw [eq,OwfCommit.V19CHVNativeSchedule.operatorScore_eq_score _ _ abort]

open scoped ENNReal in
private theorem bind_real {A : Type} [Fintype A] (μ : PMF A) (next : A → PMF Bool) :
    ((μ.bind next) true).toReal = ∑ a, (μ a).toReal * ((next a) true).toReal := by
  rw [PMF.bind_apply,tsum_fintype,ENNReal.toReal_sum
    (fun a _ => ENNReal.mul_ne_top (μ.apply_ne_top a) ((next a).apply_ne_top true))]
  simp only [ENNReal.toReal_mul]

open private OwfCommit.V19CHVTerminalTrace.law_trace_real from V19CHVTerminalTrace
open private OwfCommit.SourceRootReadout.trace_unitReference from SourceRootReadout
open private OwfCommit.V19CHVLeafScore.branchOperator_effect from V19CHVLeafScore

private theorem run_score {A : Type} (L : Program A d) (J : A → Instrument Bool d) (ρ : State d) :
    (((L.run ρ).bind fun (out,σ) => Quantum.law (J out) σ) true).toReal =
      (score L (measurementTest J true) (unitReference ρ.density)).re := by
  rw [Program.run,measured,PMF.bind_map,PMF.bind_map,bind_real,score,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro t _
  let score : JointOperator d 1 →ₗ[ℂ] ℂ := measurementTest J true (L.report t)
  change (Quantum.law L.instrument ρ t).toReal *
    (Quantum.law (J (L.report t)) (Quantum.posterior L.instrument ρ t) true).toReal =
      (score (L.instrument.branch t (unitReference ρ.density))).re
  have branch : branchOperator L.instrument t ρ.density =
      (Quantum.law L.instrument ρ t).toReal • (Quantum.posterior L.instrument ρ t).density :=
    (Quantum.posterior_weight L.instrument ρ t).symm
  rw [OwfCommit.V19CHVTerminalTrace.law_trace_real (J (L.report t)) true,
    unitReference_branch L.instrument,branch]
  have smul : unitReference ((Quantum.law L.instrument ρ t).toReal •
      (Quantum.posterior L.instrument ρ t).density) =
      (Quantum.law L.instrument ρ t).toReal • unitReference (Quantum.posterior L.instrument ρ t).density := rfl
  rw [smul,LinearMap.map_smul_of_tower,Complex.smul_re,smul_eq_mul]
  rfl

omit T in
/-- The honest physical score equals the probability of the same
report-controlled native terminal measurement. -/
theorem measurement_eq (J : Option (PublicTranscript r k × Q) → Instrument Bool d)
    (abort : measurementTest (r := 1) J true none = 0) (ρ : State d) :
    (effect P (p := p) (q := q) (fun out => NativeSenderOpening.readEffect (J (some out)) true) r [] *
      embed (bankInjection P (fun _ => 0)) ρ.density).trace.re =
      ((((nativeProgram P r k p q).run ρ).bind fun (out,σ) => Quantum.law (J out) σ) true).toReal := by
  rw [run_score,score_program_eq P _ _ _ abort]
  intro out σ
  change ((J (some out)).branch true (unitReference σ)).trace = _
  rw [unitReference_branch,OwfCommit.SourceRootReadout.trace_unitReference,
    OwfCommit.V19CHVLeafScore.branchOperator_effect]

end Program

section Selected

open V19CHVPrefixExecution V19OperationalPooledCHV V19PublicKey
open private OwfCommit.V19CHVIdealStrategy.prepend from V19CHVIdealStrategy
attribute [local irreducible] V19Grid.schedule

variable {D : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily D}
  {n : ℕ} {normal : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))
  (pick : Pick X)

/-- The native comparison program is the ordinary honest wire program
already used to obtain both witnesses in the original honest experiment. -/
theorem selected_program (m k pos : ℕ) (ctrl : Coord X) :
    nativeProgram (selectedRows X c j pick) m k pos ctrl =
      V19CHVWireOracle.honest X.recorder.circuit ((V19Abort.rule I.wire f).valid n)
        (V19CHVWireOracle.selectedOffset X c j pick) m k pos ctrl := by
  induction m generalizing pos ctrl with
  | zero => rfl
  | succ m ih =>
    rw [nativeProgram,V19CHVWireOracle.honest]
    apply congrArg (Program.continueWith _)
    funext h
    apply congrArg (Program.continueWith _)
    funext out
    rcases out with _ | ⟨bit,next⟩
    · rfl
    · exact congrArg (OwfCommit.V19CHVIdealStrategy.prepend h bit) (ih (pos+1) next)

end Selected

section Split

private theorem uniform_map {A D : Type} [Fintype A] [Fintype D] [Nonempty A] [Nonempty D] (e : A ≃ D) :
    (PMF.uniformOfFintype A).map e = PMF.uniformOfFintype D := by
  ext z
  rw [PMF.map_apply,tsum_eq_single (e.symm z)]
  · simp [PMF.uniformOfFintype_apply,Fintype.card_congr e]
  · intro a ha
    have diff : z ≠ e a := fun eq => ha ((e.eq_symm_apply).2 eq.symm)
    simp [diff]

private theorem encode_cast {a b : ℕ} (eq : a = b) (h : Bits a) (pos : ℕ) :
    encodeRow pos (cast (congrArg Bits eq) h) = encodeRow pos h := by
  subst b
  rfl

/-- Splitting plain IH at a cut changes neither its openings nor any
conditional sender state. The unqueried triangular suffix is still fresh. -/
theorem sender_split {S : Type} (sender : NativeIHSource.Sender S) (α β k pos : ℕ) (s : S) :
    sender.run (β+α) k pos s = (sender.run α (k+β) pos s).bind (fun
      | none => PMF.pure none
      | some (front,current) => (sender.run β k (pos+α) current).map
          (Option.map fun (tail,done) => (V19CHVQueryExecution.appendTail β k α front tail,done))) := by
  induction α generalizing pos s with
  | zero =>
    rw [NativeIHSource.Sender.run,PMF.pure_bind]
    change _ = (sender.run β k pos s).map (Option.map fun (tail,done) => (tail,done))
    rw [show (Option.map (fun (tail,done) => (tail,done))) = (id : Option (PublicTranscript β k × S) → _) from by
      funext out; rcases out with _ | ⟨_,_⟩ <;> rfl,PMF.map_id]
    rfl
  | succ α ih =>
    let e : Bits ((k+β)+α) ≃ Bits (k+(β+α)) := Equiv.cast (congrArg Bits (Nat.add_assoc k β α))
    conv_lhs =>
      change sender.run ((β+α)+1) k pos s
      rw [NativeIHSource.Sender.run]
    rw [NativeIHSource.Sender.run,← uniform_map e,PMF.bind_map,PMF.bind_bind]
    apply congrArg (PMF.bind _)
    funext h
    have enc : encodeRow pos (e h) = encodeRow pos h := encode_cast (Nat.add_assoc k β α) h pos
    change ((sender.bit pos s (encodeRow pos (e h))).bind _) = _
    rw [enc,PMF.bind_bind]
    apply congrArg (PMF.bind _)
    funext reply
    rcases reply with _ | ⟨b,next⟩
    · rw [PMF.pure_bind]
    · simp only [PMF.bind_map]
      rw [ih,PMF.map_bind]
      apply congrArg (PMF.bind _)
      funext front
      rcases front with _ | ⟨head,middle⟩
      · rw [PMF.pure_map]
        rfl
      · rw [PMF.map_comp,show pos+(α+1) = pos+1+α by omega]
        apply congrArg (fun label => PMF.map label _)
        funext out
        rcases out with _ | ⟨tail,done⟩ <;> rfl

end Split

section HonestPair

open V19CHVPrefixExecution V19OperationalPooledCHV V19PublicKey
open scoped ENNReal
attribute [local irreducible] V19Grid.schedule

open private OwfCommit.V19CHVOutputOracle.Memory OwfCommit.V19CHVOutputOracle.Report from V19CHVOutputOracle
open private OwfCommit.V19CHVHonestExecution.runAt OwfCommit.V19CHVHonestExecution.afterRows from V19CHVHonestExecution
open private OwfCommit.V19CHVWireOracle.startHonest OwfCommit.V19CHVWireOracle.tagResult from V19CHVWireOracle
open private OwfCommit.V19CHVSourceInput.run_reportMap from V19CHVSourceInput
open private OwfCommit.V19CHVJointOracle.labels_pure from V19CHVJointOracle

variable {D : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily D}
  {n : ℕ} {normal : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (context : PMF (Fin contexts))

local notation "C" => X.recorder.circuit
local notation "rounds₀" => V19SourceExtraction.pivots n (D n)
local notation "width₀" => V19Parameters.output n 0
local notation "Prep" => V19CHVSourceInput.selectedProgram X c j
local notation "memType" => OwfCommit.V19CHVOutputOracle.Memory X c
local notation "Out" => Option (PublicTranscript rounds₀ width₀ × Coord X)
local notation "Report" => OwfCommit.V19CHVOutputOracle.Report (contexts := contexts) X
local notation "P₀" => V19OperationalPooledCHV.program X c j context
local notation "accept" => (P₀).openingScore
local notation "seeds₀" => V19SourceExtraction.fingerprints (D n) b

local instance : Nonempty (Fin (seeds₀).experiment.seeds) :=
  ⟨⟨0,by change 0 < 2 ^ V19SourceExtraction.fingerprintBits (D n) b; positivity⟩⟩

private def honestOutput (θ : Fin contexts) (pick : Pick X) (memory : memType) :
    Out → Program (Option Report) (C).memory
  | none => Program.pure none (C).memory
  | some (τ,ctrl) => V19CHVOutputOracle.pairedProgram X c j context (θ,pick) τ memory (some ctrl)

def honestMeasurement (θ : Fin contexts) (pick : Pick X) (memory : memType) (out : Out) :
    Instrument Bool (C).memory := V19CHVTerminalTrace.readGood (honestOutput X c j context θ pick memory out) accept

private theorem honestMeasurement_abort (θ : Fin contexts) (pick : Pick X) (memory : memType) :
    measurementTest (r := 1) (honestMeasurement X c j context θ pick memory) true none = 0 := by
  ext σ : 1
  change ((honestMeasurement X c j context θ pick memory none).branch true σ).trace = 0
  rw [honestMeasurement,V19CHVTerminalTrace.trace_readGood]
  exact Finset.sum_eq_zero fun _ _ => by rfl

private def pairAt (θ : Fin contexts) (pick : Pick X) (memory : memType) (ctrl : Coord X)
    (σ : State (C).memory) : ℝ :=
  let L := selectedRows X c j pick
  let J := honestMeasurement X c j context θ pick memory
  (effect L (p := 0) (q := ctrl) (fun out => NativeSenderOpening.readEffect (J (some out)) true) rounds₀ [] *
    embed (bankInjection L (fun _ => 0)) σ.density).trace.re

private theorem runAt_selected (θ : Fin contexts) :
    OwfCommit.V19CHVHonestExecution.runAt X c j context θ = ((Prep).run (C).initial).bind (fun
      | (some (pick,some (t,ctrl,memory)),σ) =>
        ((nativeProgram (selectedRows X c j pick) rounds₀ width₀ 0 (t,ctrl)).run σ).bind fun (out,ρ) =>
          V19CHVJointOracle.labels (honestOutput X c j context θ pick memory out) ρ
      | _ => PMF.pure none) := by
  dsimp only [OwfCommit.V19CHVHonestExecution.runAt]
  rw [V19CHVSourceInput.preparedRead_run,V19CHVWireOracle.afterPreparation,Program.run_continueWith,
    PMF.map_bind,PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext out
  rcases out with ⟨_ | ⟨pick,_ | ⟨t,ctrl,memory⟩⟩,σ⟩
  · simp only [OwfCommit.V19CHVWireOracle.startHonest,Program.run_pure,PMF.pure_map,PMF.pure_bind]
    rfl
  · simp only [OwfCommit.V19CHVWireOracle.startHonest,Program.run_pure,PMF.pure_map,PMF.pure_bind]
    rfl
  · change _ = ((nativeProgram (selectedRows X c j pick) rounds₀ width₀ 0 (t,ctrl)).run σ).bind
      (fun (out,ρ) => V19CHVJointOracle.labels (honestOutput X c j context θ pick memory out) ρ)
    rw [selected_program]
    simp only [OwfCommit.V19CHVWireOracle.startHonest,OwfCommit.V19CHVSourceInput.run_reportMap,PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext out
    rcases out with ⟨_ | ⟨τ,newCtrl⟩,ρ⟩
    · exact (OwfCommit.V19CHVJointOracle.labels_pure _ _).symm
    · change OwfCommit.V19CHVHonestExecution.afterRows X c j context
        (some ((θ,pick),τ,⟨newCtrl.1,newCtrl.2,ρ,memory⟩)) =
          V19CHVJointOracle.labels (V19CHVOutputOracle.pairedProgram X c j context (θ,pick) τ memory (some newCtrl)) ρ
      rw [V19CHVOutputOracle.paired_law,OwfCommit.V19CHVHonestExecution.afterRows,
        V19CHVWireOracle.complete_law]
      apply congrArg (PMF.bind _)
      funext done
      cases done with
      | none => rfl
      | some ready => exact V19CHVJointOracle.readyProgram_law P₀ (θ,pick) τ ready

/-- The honest probability for the public-only oracle, including the
original preparation, the chosen context and the full paired readout. -/
def honestProbability : ℝ :=
  ∑ θ : Fin contexts, (context θ).toReal *
    ∑ path : (Prep).Path, (Quantum.law (Prep).instrument (C).initial path).toReal *
      match (Prep).report path with
      | some (pick,some (t,ctrl,memory)) => pairAt X c j context θ pick memory (t,ctrl)
          (Quantum.posterior (Prep).instrument (C).initial path)
      | _ => 0

theorem honestProbability_eq : honestProbability X c j context = V19CHVUniformTarget.honest X c j context := by
  rw [V19CHVUniformTarget.honest_eq,V19CHVHonestExecution.score,V19CHVHonestExecution.law,PMF.map_bind,bind_real]
  unfold honestProbability
  apply Finset.sum_congr rfl
  intro θ _
  congr 1
  rw [runAt_selected,PMF.map_bind,Program.run,measured,PMF.bind_map,PMF.bind_map,bind_real]
  apply Finset.sum_congr rfl
  intro path _
  congr 1
  simp only [Function.comp_apply]
  have abort : accept (none : Option Report) = false := rfl
  rcases (Prep).report path with _ | ⟨pick,_ | ⟨t,ctrl,memory⟩⟩
  · change 0 = ((PMF.pure (none : Option Report)).map accept true).toReal
    rw [PMF.pure_map,abort]
    simp
  · change 0 = ((PMF.pure (none : Option Report)).map accept true).toReal
    rw [PMF.pure_map,abort]
    simp
  · let J := honestMeasurement X c j context θ pick memory
    have compared := measurement_eq (selectedRows X c j pick) (p := 0) (q := (t,ctrl)) J
      (honestMeasurement_abort X c j context θ pick memory) (Quantum.posterior (Prep).instrument (C).initial path)
    simpa only [pairAt,honestMeasurement,V19CHVTerminalTrace.law_readGood,PMF.map_bind,J] using compared

variable (cut : Fin (V19SourceExtraction.pivots n (D n)+1))

local notation "tail₀" => rounds₀-cut.val
local notation "cutWidth" => width₀+tail₀
local notation "CutOut" => Option (PublicTranscript cut.val cutWidth × Coord X)

private def cutOutput (θ : Fin contexts) (pick : Pick X) (memory : memType) (out : CutOut) :
    Program (Option Report) (C).memory :=
  V19CHVQueryStrategy.pairedAtStop X c j context (θ,pick) memory (out.map fun p => ⟨cut,p⟩)

/-- At the extraction cut the retained public sender uses the identical
native honest suffix and paired call, scored by the honest opening test. -/
def cutMeasurement (θ : Fin contexts) (pick : Pick X) (memory : memType) (out : CutOut) :
    Instrument Bool (C).memory := V19CHVTerminalTrace.readGood (cutOutput X c j context cut θ pick memory out) accept

private theorem cutMeasurement_abort (θ : Fin contexts) (pick : Pick X) (memory : memType) :
    measurementTest (r := 1) (cutMeasurement X c j context cut θ pick memory) true none = 0 := by
  ext σ : 1
  change ((cutMeasurement X c j context cut θ pick memory none).branch true σ).trace = 0
  rw [cutMeasurement,V19CHVTerminalTrace.trace_readGood]
  exact Finset.sum_eq_zero fun _ _ => by rfl

def cutScore (θ : Fin contexts) (pick : Pick X) (memory : memType) (ctrl : Coord X) (σ : State (C).memory) : ℝ :=
  let L := selectedRows X c j pick
  let J := cutMeasurement X c j context cut θ pick memory
  (effect L (p := 0) (q := ctrl) (fun out => NativeSenderOpening.readEffect (J (some out)) true) cut.val [] *
    embed (bankInjection L (fun _ => 0)) σ.density).trace.re

theorem cutScore_eq_native (θ : Fin contexts) (pick : Pick X) (memory : memType) (ctrl : Coord X)
    (σ : State (C).memory) : cutScore X c j context cut θ pick memory ctrl σ =
      ((((nativeProgram (selectedRows X c j pick) cut.val cutWidth 0 ctrl).run σ).bind
        (fun (out,ρ) => V19CHVJointOracle.labels (cutOutput X c j context cut θ pick memory out) ρ)).map accept true).toReal := by
  have compared := measurement_eq (selectedRows X c j pick) (p := 0) (q := ctrl)
    (cutMeasurement X c j context cut θ pick memory) (cutMeasurement_abort X c j context cut θ pick memory) σ
  simpa only [cutScore,cutMeasurement,V19CHVTerminalTrace.law_readGood,PMF.map_bind] using compared

open private OwfCommit.V19CHVQueryExecution.completeTranscript from V19CHVQueryExecution
open private OwfCommit.V19CHVQueryStrategy.lengths from V19CHVQueryStrategy

private theorem cast_run {A : Type} (sender : NativeIHSource.Sender A) {m n : ℕ} (eq : m = n)
    (k pos : ℕ) (σ : A) :
    (sender.run m k pos σ).map (Option.map fun (τ,q) =>
      (OwfCommit.V19CHVQueryExecution.completeTranscript eq τ,q)) = sender.run n k pos σ := by
  subst n
  have same : (Option.map fun (τ,q) => (OwfCommit.V19CHVQueryExecution.completeTranscript rfl τ,q)) =
      (id : Option (PublicTranscript m k × A) → _) := by
    funext out
    rcases out with _ | ⟨_,_⟩ <;> rfl
  rw [same,PMF.map_id]

private theorem native_pair_cut (θ : Fin contexts) (pick : Pick X) (memory : memType) (ctrl : Coord X)
    (σ : State (C).memory) :
    ((nativeProgram (selectedRows X c j pick) rounds₀ width₀ 0 ctrl).run σ).bind
      (fun (out,ρ) => V19CHVJointOracle.labels (honestOutput X c j context θ pick memory out) ρ) =
    ((nativeProgram (selectedRows X c j pick) cut.val cutWidth 0 ctrl).run σ).bind
      (fun (out,ρ) => V19CHVJointOracle.labels (cutOutput X c j context cut θ pick memory out) ρ) := by
  let sender := V19CausalIH.wireSender C ((V19Abort.rule I.wire f).valid n) (V19CHVWireOracle.selectedOffset X c j pick)
  let finish (out : Option (PublicTranscript rounds₀ width₀ × V19CausalIH.WireState C)) : PMF (Option Report) :=
    match out with
    | none => PMF.pure none
    | some (τ,t,c',ρ) => V19CHVJointOracle.labels
        (V19CHVOutputOracle.pairedProgram X c j context (θ,pick) τ memory (some (t,c'))) ρ
  let after (out : Option (PublicTranscript cut.val cutWidth × V19CausalIH.WireState C)) : PMF (Option Report) :=
    match out with
    | none => PMF.pure none
    | some (τ,t,c',ρ) => V19CHVJointOracle.labels
        (cutOutput X c j context cut θ pick memory (some (τ,t,c'))) ρ
  have full : ((nativeProgram (selectedRows X c j pick) rounds₀ width₀ 0 ctrl).run σ).bind
      (fun (out,ρ) => V19CHVJointOracle.labels (honestOutput X c j context θ pick memory out) ρ) =
    (sender.run rounds₀ width₀ 0 (ctrl.1,ctrl.2,σ)).bind finish := by
    rw [selected_program]
    unfold sender
    rw [← V19CHVWireOracle.honest_law,PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext out
    rcases out with ⟨_ | ⟨τ,t,c'⟩,ρ⟩
    · exact OwfCommit.V19CHVJointOracle.labels_pure _ _
    · rfl
  have prefixLaw : ((nativeProgram (selectedRows X c j pick) cut.val cutWidth 0 ctrl).run σ).bind
      (fun (out,ρ) => V19CHVJointOracle.labels (cutOutput X c j context cut θ pick memory out) ρ) =
    (sender.run cut.val cutWidth 0 (ctrl.1,ctrl.2,σ)).bind after := by
    rw [selected_program]
    unfold sender
    rw [← V19CHVWireOracle.honest_law,PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext out
    rcases out with ⟨_ | ⟨τ,t,c'⟩,ρ⟩
    · exact OwfCommit.V19CHVJointOracle.labels_pure _ _
    · rfl
  rw [full,prefixLaw,← cast_run sender (OwfCommit.V19CHVQueryStrategy.lengths cut) width₀ 0 (ctrl.1,ctrl.2,σ),
    PMF.bind_map,sender_split sender cut.val tail₀ width₀ 0 (ctrl.1,ctrl.2,σ),PMF.bind_bind]
  simp only [Nat.zero_add]
  apply congrArg (PMF.bind _)
  funext out
  rcases out with _ | ⟨τ,t,c',ρ⟩
  · rw [PMF.pure_bind]
    rfl
  · simp only [PMF.bind_map]
    change _ = V19CHVJointOracle.labels (V19CHVQueryExecution.selectedFinish X c j context (θ,pick)
      (OwfCommit.V19CHVQueryStrategy.lengths cut) memory (some (τ,t,c'))) ρ
    rw [V19CHVQueryExecution.selectedFinish_law]
    apply congrArg (PMF.bind _)
    funext result
    rcases result with _ | ⟨tail,t',c'',σ'⟩
    · rfl
    · exact V19CHVOutputOracle.paired_law X c j context (θ,pick)
        (OwfCommit.V19CHVQueryExecution.completeTranscript (OwfCommit.V19CHVQueryStrategy.lengths cut)
          (V19CHVQueryExecution.appendTail tail₀ width₀ cut.val τ tail)) memory (t',c'') σ'

/-- The honest experiment with the same cut-sized public bank as the
extraction experiment, followed by the original honest suffix. -/
def honestAtCutProbability : ℝ :=
  ∑ θ : Fin contexts, (context θ).toReal *
    ∑ path : (Prep).Path, (Quantum.law (Prep).instrument (C).initial path).toReal *
      match (Prep).report path with
      | some (pick,some (t,ctrl,memory)) => cutScore X c j context cut θ pick memory (t,ctrl)
          (Quantum.posterior (Prep).instrument (C).initial path)
      | _ => 0

theorem honestAtCutProbability_eq : honestAtCutProbability X c j context cut = V19CHVUniformTarget.honest X c j context := by
  rw [V19CHVUniformTarget.honest_eq,V19CHVHonestExecution.score,V19CHVHonestExecution.law,PMF.map_bind,bind_real]
  unfold honestAtCutProbability
  apply Finset.sum_congr rfl
  intro θ _
  congr 1
  rw [runAt_selected,PMF.map_bind,Program.run,measured,PMF.bind_map,PMF.bind_map,bind_real]
  apply Finset.sum_congr rfl
  intro path _
  congr 1
  simp only [Function.comp_apply]
  have abort : accept (none : Option Report) = false := rfl
  rcases (Prep).report path with _ | ⟨pick,_ | ⟨t,ctrl,memory⟩⟩
  · change 0 = ((PMF.pure (none : Option Report)).map accept true).toReal
    rw [PMF.pure_map,abort]
    simp
  · change 0 = ((PMF.pure (none : Option Report)).map accept true).toReal
    rw [PMF.pure_map,abort]
    simp
  · let σ := Quantum.posterior (Prep).instrument (C).initial path
    change cutScore X c j context cut θ pick memory (t,ctrl) σ =
      ((((nativeProgram (selectedRows X c j pick) rounds₀ width₀ 0 (t,ctrl)).run σ).bind
        (fun (out,ρ) => V19CHVJointOracle.labels (honestOutput X c j context θ pick memory out) ρ)).map accept true).toReal
    rw [native_pair_cut X c j context cut θ pick memory (t,ctrl) σ]
    exact cutScore_eq_native X c j context cut θ pick memory (t,ctrl) σ

end HonestPair

end
end OwfCommit.V19CHVPublicHonest
