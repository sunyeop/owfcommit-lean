import OwfCommit.Commitment.SharedCommitment
import OwfCommit.Binding.PolicyRealization
import OwfCommit.Simulation.MatchedSimulation

/-!
# Hiding of sequentially repeated XOR shares

Couple the sender randomness for the two committed bits so that only the
chosen component's share changes. The other components have the same bits,
and each copy still receives independent sender randomness.
-/

namespace OwfCommit.SharedHiding

open ClassicalInteraction HonestOpening SharedCommitment
open scoped ENNReal

noncomputable section

private def flipAt {g : ℕ} (i : Fin g) (xs : Bits g) (j : Fin g) : Bool :=
  if j = i then !xs j else xs j

private theorem flipAt_involutive {g : ℕ} (i : Fin g) : Function.Involutive (flipAt i) := by
  intro xs
  funext j
  by_cases h : j = i <;> simp [flipAt, h]

private def flipEquiv {g : ℕ} (i : Fin g) : Equiv.Perm (Bits g) :=
  ⟨flipAt i, flipAt i, flipAt_involutive i, flipAt_involutive i⟩

private theorem parity_flipAt {g : ℕ} (xs : Bits g) (i : Fin g) :
    parity (List.ofFn (flipAt i xs)) = !(parity (List.ofFn xs)) := by
  induction g with
  | zero => exact Fin.elim0 i
  | succ g ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · have tail : (fun j : Fin g => flipAt 0 xs j.succ) = fun j => xs j.succ := by
        funext j
        simp [flipAt]
      simp only [List.ofFn_succ, tail]
      change xor (flipAt 0 xs 0) (parity (List.ofFn fun j : Fin g => xs j.succ)) =
        !(xor (xs 0) (parity (List.ofFn fun j : Fin g => xs j.succ)))
      simp only [flipAt, ite_true]
      cases xs 0 <;> cases parity (List.ofFn fun j : Fin g => xs j.succ) <;> rfl
    · have tail : (fun k : Fin g => flipAt j.succ xs k.succ) = flipAt j (fun k => xs k.succ) := by
        funext k
        simp [flipAt]
      simp only [List.ofFn_succ, tail]
      change xor (flipAt j.succ xs 0) (parity (List.ofFn (flipAt j fun k : Fin g => xs k.succ))) =
        !(xor (xs 0) (parity (List.ofFn fun k : Fin g => xs k.succ)))
      rw [ih]
      have hn : (0 : Fin (g+1)) ≠ j.succ := fun h => Nat.succ_ne_zero _ (congrArg Fin.val h.symm)
      simp only [flipAt, hn, ite_false]
      cases xs 0 <;> cases parity (List.ofFn fun k : Fin g => xs k.succ) <;> rfl

/-- Permute the uniform share tape to couple the two committed bits at an
arbitrary distinguished component. -/
def shareCoupling {g : ℕ} (target : Fin (g+1)) : Equiv.Perm (Bits g) :=
  Fin.cases (Equiv.refl _) flipEquiv target

theorem honestShares_coupled {g : ℕ} (target : Fin (g+1)) (b : Bool) (t : Bits g) (i : Fin (g+1)) :
    honestShares (!b) (shareCoupling target t) i =
      if i = target then !(honestShares b t i) else honestShares b t i := by
  refine Fin.cases ?_ (fun k => ?_) target
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp only [shareCoupling, honestShares, Fin.cases_zero, Equiv.refl_apply, ite_true]
      cases b <;> cases parity (List.ofFn t) <;> rfl
    · simp [shareCoupling, honestShares]
  · refine Fin.cases ?_ (fun j => ?_) i
    · change xor (!b) (parity (List.ofFn (flipAt k t))) =
        if (0 : Fin (g+1)) = k.succ then !(xor b (parity (List.ofFn t))) else xor b (parity (List.ofFn t))
      have hn : (0 : Fin (g+1)) ≠ k.succ := fun h => Nat.succ_ne_zero _ (congrArg Fin.val h.symm)
      rw [ite_eq_right hn, parity_flipAt]
      cases b <;> cases parity (List.ofFn t) <;> rfl
    · change flipAt k t j = if j.succ = k.succ then !t j else t j
      simp [flipAt]

def mean {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ a, f a

theorem mean_const (α : Type*) [Fintype α] [Nonempty α] (x : ℝ) :
    mean (fun _ : α => x) = x := by
  rw [mean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact_mod_cast Fintype.card_ne_zero

theorem mean_congr {α : Type*} [Fintype α] (f g : α → ℝ) (h : ∀ a, f a = g a) :
    mean f = mean g :=
  congrArg mean (funext h)

theorem mean_through {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    mean (fun a => f (e a)) = mean f := by
  rw [mean, mean, Fintype.card_congr e, e.sum_comp]

theorem mean_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    mean f = mean (fun a => mean (fun b => f (a,b))) := by
  simp only [mean, Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type, ← Finset.mul_sum]
  ring

theorem mean_mul {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    mean (fun a => c * f a) = c * mean f := by
  simp only [mean, ← Finset.mul_sum]
  ring

theorem mean_sum {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    mean (fun a => ∑ b, f a b) = ∑ b, mean (fun a => f a b) := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_comm

private theorem mean_gap_le {α : Type*} [Fintype α] [Nonempty α] (f g : α → ℝ) (δ : ℝ)
    (h : ∀ a, |f a - g a| ≤ δ) : |mean f - mean g| ≤ δ := by
  have hcard : 0 ≤ (Fintype.card α : ℝ)⁻¹ := by positivity
  change |(Fintype.card α : ℝ)⁻¹ * (∑ a, f a) -
    (Fintype.card α : ℝ)⁻¹ * (∑ a, g a)| ≤ δ
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hcard]
  calc
    _ ≤ (Fintype.card α : ℝ)⁻¹ * ∑ a, |f a - g a| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hcard
    _ ≤ mean (fun _ : α => δ) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => h a) hcard
    _ = _ := mean_const α δ

abbrev Outcome := Transcript × Option Message

private def prepend (prior : Transcript) (x : Outcome) : Outcome :=
  (prior ++ x.1, x.2)

def output {messages : Finset Message} : {k : ℕ} → PublicTrace (↥messages) k → Outcome
  | 0, _ => ([], none)
  | _+1, (m, none) => ([], some m)
  | _+1, (m, some (r, trace)) => prepend [(m, r.val)] (output trace)

theorem output_injective {messages : Finset Message} (k : ℕ) :
    Function.Injective (output (messages := messages) (k := k)) := by
  induction k with
  | zero =>
    intro a b _
    change Unit at a b
    cases a
    cases b
    rfl
  | succ k ih =>
    intro a b same
    change Message × Option (↥messages × PublicTrace (↥messages) k) at a b
    rcases a with ⟨m, _ | ⟨r, a⟩⟩ <;> rcases b with ⟨m', _ | ⟨r', b⟩⟩
    · have hm : m = m' := by simpa [output] using congrArg Prod.snd same
      cases hm
      rfl
    · simp [output, prepend] at same
    · simp [output, prepend] at same
    · have left := congrArg Prod.fst same
      have right := congrArg Prod.snd same
      simp only [output, prepend, List.singleton_append, List.cons.injEq, Prod.mk.injEq] at left
      have htail : a = b := ih (Prod.ext left.2 right)
      cases htail
      exact congrArg₂ Prod.mk left.1.1 (congrArg some (Prod.ext (Subtype.ext left.1.2) rfl))

def play {messages : Finset Message} (Q : ReplyPolicy messages) (send : Transcript → Message)
    (abort : Transcript → Message → ℝ) : ℕ → (Transcript → ℝ) → Transcript → ℝ
  | 0, finish, t => finish t
  | k+1, finish, t =>
    let m := send t
    ∑ o, Q.transition t m o * (match o with
      | none => abort t m
      | some r => play Q send abort k finish (t ++ [(m, r.val)]))

theorem play_append {messages : Finset Message} (Q : ReplyPolicy messages)
    (send : Transcript → Message) (abort : Transcript → Message → ℝ)
    (k l : ℕ) (finish : Transcript → ℝ) (t : Transcript) :
    play Q send abort (k+l) finish t = play Q send abort k (play Q send abort l finish) t := by
  induction k generalizing t with
  | zero => simp [play]
  | succ k ih =>
    rw [Nat.succ_add, play, play]
    apply Finset.sum_congr rfl
    rintro (_ | r) _
    · rfl
    · simp only [ih]

theorem play_range {messages : Finset Message} (Q : ReplyPolicy messages)
    (send : Transcript → Message) (abort : Transcript → Message → ℝ) (finish : Transcript → ℝ)
    (hA : ∀ t m, abort t m ∈ Set.Icc 0 1) (hF : ∀ t, finish t ∈ Set.Icc 0 1) (k : ℕ) (t : Transcript) :
    play Q send abort k finish t ∈ Set.Icc 0 1 := by
  induction k generalizing t with
  | zero => exact hF t
  | succ k ih =>
    let m := send t
    let c : Option (↥messages) → ℝ := fun o => match o with
      | none => abort t m
      | some r => play Q send abort k finish (t ++ [(m, r.val)])
    have hc (o) : c o ∈ Set.Icc 0 1 := by cases o; exacts [hA _ _, ih _]
    change (∑ o, Q.transition t m o * c o) ∈ Set.Icc 0 1
    refine ⟨Finset.sum_nonneg (fun o _ => mul_nonneg (Q.nonneg t m o) (hc o).1), ?_⟩
    calc
      _ ≤ ∑ o, Q.transition t m o := Finset.sum_le_sum fun o _ =>
        mul_le_of_le_one_right (Q.nonneg t m o) (hc o).2
      _ = _ := Q.total t m

private theorem play_gap {messages : Finset Message} (Q : ReplyPolicy messages) (send : Transcript → Message)
    (abort : Transcript → Message → ℝ) (f g : Transcript → ℝ) (δ : ℝ) (hd : 0 ≤ δ)
    (k : ℕ) (t : Transcript) (h : ∀ t', t'.length = t.length + k → |f t' - g t'| ≤ δ) :
    |play Q send abort k f t - play Q send abort k g t| ≤ δ := by
  induction k generalizing t with
  | zero => exact h _ (by simp)
  | succ k ih =>
    let m := send t
    let F (x : Transcript → ℝ) (o : Option (↥messages)) := match o with
      | none => abort t m
      | some r => play Q send abort k x (t ++ [(m, r.val)])
    have hF (o : Option (↥messages)) : |F f o - F g o| ≤ δ := by
      cases o with
      | none => simpa only [F, sub_self, abs_zero] using hd
      | some r =>
        apply ih
        intro t' ht'
        apply h
        simp only [List.length_append, List.length_singleton] at ht'
        omega
    change |(∑ o, Q.transition t m o * F f o) - ∑ o, Q.transition t m o * F g o| ≤ δ
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ o, |Q.transition t m o * F f o - Q.transition t m o * F g o| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ o, Q.transition t m o * δ := by
        apply Finset.sum_le_sum
        intro o _
        rw [← mul_sub, abs_mul, abs_of_nonneg (Q.nonneg t m o)]
        exact mul_le_mul_of_nonneg_left (hF o) (Q.nonneg t m o)
      _ = _ := by rw [← Finset.sum_mul, Q.total, one_mul]

theorem play_sender_eq {messages : Finset Message} (Q : ReplyPolicy messages)
    (left right : Transcript → Message) (abort : Transcript → Message → ℝ)
    (finish : Transcript → ℝ) (k : ℕ) (t : Transcript)
    (same : ∀ t', t.length ≤ t'.length → t'.length < t.length + k → left t' = right t') :
    play Q left abort k finish t = play Q right abort k finish t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    have ht := same t le_rfl (by omega)
    rw [play, play, ht]
    apply Finset.sum_congr rfl
    rintro (_ | r) _
    · rfl
    · congr 1
      apply ih
      intro t' hlow hhigh
      simp only [List.length_append, List.length_singleton] at hlow hhigh
      exact same t' (by omega) (by omega)

private theorem mean_play_finish {messages : Finset Message} {α : Type*} [Fintype α] [Nonempty α]
    (Q : ReplyPolicy messages) (send : Transcript → Message) (abort : Transcript → Message → ℝ)
    (terminal : α → Transcript → ℝ) (k : ℕ) (t : Transcript) :
    mean (fun a => play Q send abort k (terminal a) t) =
    play Q send abort k (fun t' => mean (fun a => terminal a t')) t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    simp only [play, mean_sum]
    apply Finset.sum_congr rfl
    intro o _
    rw [mean_mul]
    congr 1
    cases o
    · exact mean_const _ _
    · exact ih _

def shiftPolicy {messages : Finset Message} (Q : ReplyPolicy messages) (prior : Transcript) :
    ReplyPolicy messages where
  transition t := Q.transition (prior ++ t)
  nonneg t := Q.nonneg (prior ++ t)
  total t := Q.total (prior ++ t)

theorem play_shift {messages : Finset Message} (Q : ReplyPolicy messages)
    (global localSend : Transcript → Message) (abort : Transcript → Message → ℝ) (finish : Transcript → ℝ)
    (prior t : Transcript) (k span : ℕ) (hk : t.length + k ≤ span)
    (agree : ∀ u, u.length < span → global (prior ++ u) = localSend u) :
    play Q global abort k finish (prior ++ t) =
      play (shiftPolicy Q prior) localSend (fun u m => abort (prior ++ u) m) k
        (fun u => finish (prior ++ u)) t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [play, play, agree t (by omega)]
    apply Finset.sum_congr rfl
    rintro (_ | r) _
    · rfl
    · congr 1
      change play Q global abort k finish ((prior ++ t) ++ [(localSend t, r.val)]) =
        play (shiftPolicy Q prior) localSend (fun u m => abort (prior ++ u) m) k
          (fun u => finish (prior ++ u)) (t ++ [(localSend t, r.val)])
      rw [List.append_assoc]
      exact ih _ (by simp; omega)

private theorem play_replay {messages : Finset Message} (Q : ReplyPolicy messages)
    (P : BitProtocol) (n : ℕ) (b : Bool) (s : Bits (P.senderCoins n))
    (test : Outcome → ℝ) (k : ℕ) (t : Transcript) :
    play Q (P.send n b s) (fun t m => test (t, some m)) k (fun t => test (t, none)) t =
      ∑ path : ReplyPath (↥messages) k,
        let trace := replay P Q.receiver n b s k t path
        Q.likelihood k t trace * test (prepend t (output trace)) := by
  induction k generalizing t with
  | zero =>
    change test (t, none) = ∑ _ : Unit, 1 * test (t ++ [], none)
    simp
  | succ k ih =>
    rw [play, Fintype.sum_option]
    change _ = ∑ path : Option (↥messages × ReplyPath (↥messages) k), _
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp only [replay, ReplyPolicy.likelihood, output]
    simp only [ih, prepend, List.append_nil, List.append_assoc, Finset.mul_sum, mul_assoc]

private theorem play_tapeBlock {messages : Finset Message} (Q : ReplyPolicy messages)
    (P : BitProtocol) (n : ℕ) (b : Bool) (s : Bits (P.senderCoins n)) (test : Outcome → ℝ) :
    play Q (P.send n b s) (fun t m => test (t, some m)) (P.rounds n) (fun t => test (t, none)) [] =
      ∑ u : Label P n Q.receiver, (tapeBlock P Q.receiver n b s u).trace.re * test (output u.val) := by
  classical
  let R := Q.receiver
  let f (u : Label P n R) := Q.likelihood (P.rounds n) [] u.val * test (output u.val)
  let lab (path : ReplyPath (↥messages) (P.rounds n)) := replayLabel P R n b s path
  rw [play_replay]
  change (∑ path, f (lab path)) =
    ∑ u : Label P n R, (tapeBlock P R n b s u).trace.re * test (output u.val)
  have entered (u : Label P n R) :
      (tapeBlock P R n b s u).trace.re * test (output u.val) =
        ∑ path, if lab path = u then f u else 0 := by
    simp only [tapeBlock, Matrix.trace_sum, Complex.re_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro path _
    change (ite (lab path = u) (R.runBranch (P.rounds n) [] u.val R.initial) 0).trace.re *
      test (output u.val) = _
    by_cases he : lab path = u
    · rw [ite_eq_left he, ite_eq_left he, Q.runBranch, Matrix.trace_smul,
        Q.receiver.initial_trace, Complex.real_smul, mul_one, Complex.ofReal_re]
    · rw [ite_eq_right he, ite_eq_right he]
      simp
  simp_rw [entered]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro path _
  rw [Finset.sum_eq_single (lab path)]
  · simp
  · intro u _ hu
    exact ite_eq_right (Ne.symm hu)
  · simp

theorem mean_play {messages : Finset Message} (Q : ReplyPolicy messages)
    (P : BitProtocol) (n : ℕ) (b : Bool) (test : Outcome → ℝ) :
    mean (fun (s : Bits (P.senderCoins n)) =>
      play Q (P.send n b s) (fun t m => test (t, some m)) (P.rounds n) (fun t => test (t, none)) []) =
      ∑ u : Label P n Q.receiver, probability P Q.receiver n b u * test (output u.val) := by
  simp_rw [play_tapeBlock]
  rw [mean_sum]
  apply Finset.sum_congr rfl
  intro u _
  let f (s : Bits (P.senderCoins n)) := (tapeBlock P Q.receiver n b s u).trace.re
  have mass : probability P Q.receiver n b u = mean f := by
    unfold probability block
    rw [Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, Matrix.trace_sum, Complex.re_sum]
    rfl
  rw [mass, mul_comm (mean f), ← mean_mul]
  exact mean_congr _ _ (fun s => mul_comm _ _)

private theorem play_copy_gap {messages : Finset Message} (Q : ReplyPolicy messages)
    (P : BitProtocol) (n : ℕ) (test : Outcome → ℝ) (hTest : ∀ x, test x ∈ Set.Icc 0 1)
    {ε : ℝ} (hide : ClassicalTranscriptBound P n (ENNReal.ofReal ε)) (hε : 0 ≤ ε)
    (a b : Bool) :
    |mean (fun (s : Bits (P.senderCoins n)) =>
        play Q (P.send n a s) (fun t m => test (t, some m)) (P.rounds n) (fun t => test (t, none)) []) -
      mean (fun (s : Bits (P.senderCoins n)) =>
        play Q (P.send n b s) (fun t m => test (t, some m)) (P.rounds n) (fun t => test (t, none)) [])| ≤ ε := by
  let C : MatchedSimulation.Continuation P n := {
    receiver := Q.receiver
    score u := test (output u.val)
    range u := hTest _ }
  rw [mean_play, mean_play]
  change |C.mean a - C.mean b| ≤ ε
  have h := ENNReal.ofReal_le_ofReal_iff hε |>.mp
    (C.bias_le.trans (quantumView_le_of_classical P n hide Q.receiver))
  cases a <;> cases b
  · simpa only [sub_self, abs_zero] using hε
  · exact h
  · rw [abs_sub_comm]
    exact h
  · simpa only [sub_self, abs_zero] using hε

/-- The actual local copy, with the public copy index fixed in its code. -/
def copyProtocol (C : Copies) (n : ℕ) (i : Fin (C.count n)) : BitProtocol where
  rounds _ := C.span n
  senderCoins _ := C.senderWidth n
  receiverCoins _ := C.receiverWidth n
  send _ := (C.selectedCode n i).send
  reply _ := (C.selectedCode n i).reply
  openBit _ := (C.selectedCode n i).reveal
  verify _ t b w := ((C.selectedCode n i).decode t w).any fun c =>
    c.bit == b && c.verify (C.primitives n)

private def dispatch (C : Copies) (n : ℕ)
    (bits : Fin (C.count n) → Bool) (tapes : Fin (C.count n) → Bits (C.senderWidth n))
    (t : Transcript) : Message :=
  let slot := t.length / C.span n
  if hi : slot < C.count n then
    let i : Fin (C.count n) := ⟨slot, hi⟩
    (C.selectedCode n i).send (bits i) (tapes i) (C.readCopy n t i)
  else []

private theorem dispatch_local (C : Copies) (n : ℕ)
    (bits : Fin (C.count n) → Bool) (tapes : Fin (C.count n) → Bits (C.senderWidth n))
    (i : Fin (C.count n)) (prior t : Transcript) (hp : prior.length = i.val * C.span n)
    (ht : t.length < C.span n) :
    dispatch C n bits tapes (prior ++ t) = (C.selectedCode n i).send (bits i) (tapes i) t := by
  have slot : (prior ++ t).length / C.span n = i.val := by
    rw [List.length_append, hp, Nat.mul_comm i.val, Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt ht, Nat.add_zero]
  have hlocal : C.readCopy n (prior ++ t) i = t := by
    unfold Copies.readCopy
    rw [← hp, List.drop_append, Nat.sub_self]
    simp only [List.drop_length, List.drop_zero, List.nil_append]
    exact List.take_of_length_le ht.le
  simp only [dispatch, slot, dite_eq_left i.isLt, hlocal]

private theorem dispatch_eq (C : Copies) (n : ℕ) (i : Fin (C.count n))
    {a b : Fin (C.count n) → Bool} {s t : Fin (C.count n) → Bits (C.senderWidth n)}
    (hb : ∀ j, j ≠ i → a j = b j) (hs : ∀ j, j ≠ i → s j = t j)
    (u : Transcript) (h : u.length / C.span n ≠ i.val) :
    dispatch C n a s u = dispatch C n b t u := by
  by_cases hj : u.length / C.span n < C.count n
  · simp only [dispatch, dite_eq_left hj]
    let j : Fin (C.count n) := ⟨u.length / C.span n, hj⟩
    have hji : j ≠ i := fun he => h (congrArg Fin.val he)
    change (C.selectedCode n j).send (a j) (s j) (C.readCopy n u j) =
      (C.selectedCode n j).send (b j) (t j) (C.readCopy n u j)
    rw [hb j hji, hs j hji]
  · simp only [dispatch, dite_eq_right hj]

theorem play_finish_eq {messages : Finset Message} (Q : ReplyPolicy messages)
    (send : Transcript → Message) (abort : Transcript → Message → ℝ) (f g : Transcript → ℝ)
    (k : ℕ) (t : Transcript) (same : ∀ u, u.length = t.length+k → f u = g u) :
    play Q send abort k f t = play Q send abort k g t := by
  have h := play_gap Q send abort f g 0 le_rfl k t (fun u hu => by simp [same u hu])
  exact sub_eq_zero.mp ((abs_le.mp h).2.antisymm (by simpa using (abs_le.mp h).1))

private theorem slot_before (C : Copies) (n : ℕ) (i : Fin (C.count n)) (t : Transcript)
    (h : t.length < i.val * C.span n) : t.length / C.span n ≠ i.val := by
  intro he
  have hm : t.length / C.span n * C.span n ≤ t.length := Nat.div_mul_le_self ..
  rw [he] at hm
  exact Nat.not_lt_of_ge hm h

private theorem slot_after (C : Copies) (n : ℕ) (i : Fin (C.count n)) (t : Transcript)
    (h : i.val * C.span n + C.span n ≤ t.length) : t.length / C.span n ≠ i.val := by
  have hs : 0 < C.span n := Nat.zero_lt_succ _
  have hi : (i.val+1) * C.span n ≤ t.length := by rwa [Nat.add_mul, Nat.one_mul]
  have hd := (Nat.le_div_iff_mul_le hs).mpr hi
  omega

section Scheduled

variable (C : Copies) (n : ℕ) {messages : Finset Message} (Q : ReplyPolicy messages)
  (test : Outcome → ℝ)

private def scheduled (bits : Fin (C.count n) → Bool) : ℝ :=
  mean fun (tapes : Fin (C.count n) → Bits (C.senderWidth n)) =>
    play Q (dispatch C n bits tapes) (fun t m => test (t, some m)) (C.count n * C.span n)
      (fun t => test (t, none)) []

private theorem play_at_slot {a b : Fin (C.count n) → Bool}
    {s t : Fin (C.count n) → Bits (C.senderWidth n)} (i : Fin (C.count n))
    (hbits : ∀ j, j ≠ i → a j = b j) (htape : ∀ j, j ≠ i → s j = t j) :
    let abort := fun u m => test (u, some m)
    let finish := fun u => test (u, none)
    let base := dispatch C n a s
    let offset := i.val * C.span n
    let rest := (C.count n - (i.val+1)) * C.span n
    let downstream := play Q base abort rest finish
    play Q (dispatch C n b t) abort (C.count n * C.span n) finish [] =
      play Q base abort offset
        (fun p => play (shiftPolicy Q p) ((C.selectedCode n i).send (b i) (t i))
          (fun u m => abort (p ++ u) m) (C.span n) (fun u => downstream (p ++ u)) []) [] := by
  dsimp only
  let abort := fun u m => test (u, some m)
  let finish := fun u => test (u, none)
  let base := dispatch C n a s
  let send := dispatch C n b t
  let offset := i.val * C.span n
  let rest := (C.count n - (i.val+1)) * C.span n
  let downstream := play Q base abort rest finish
  have counts : C.count n * C.span n = offset + (C.span n + rest) := by
    have he : C.count n = (i.val+1) + (C.count n - (i.val+1)) := by omega
    calc
      _ = ((i.val+1) + (C.count n - (i.val+1))) * C.span n := congrArg (· * C.span n) he
      _ = _ := by simp [offset, rest, Nat.add_mul, Nat.add_assoc]
  change play Q send abort (C.count n * C.span n) finish [] = _
  have hmiddle : play Q send abort (C.span n+rest) finish =
      play Q send abort (C.span n) (play Q send abort rest finish) :=
    funext (play_append Q send abort (C.span n) rest finish)
  rw [counts, play_append, hmiddle]
  have hprefix : play Q send abort offset (play Q send abort (C.span n) (play Q send abort rest finish)) [] =
      play Q base abort offset (play Q send abort (C.span n) (play Q send abort rest finish)) [] := by
    apply play_sender_eq
    intro u _ hu
    exact (dispatch_eq C n i hbits htape u (slot_before C n i u (by simpa [offset] using hu))).symm
  rw [hprefix]
  apply play_finish_eq
  intro p hp'
  have hp : p.length = offset := by simpa using hp'
  have hr :
      play Q send abort (C.span n) (play Q send abort rest finish) p =
        play Q send abort (C.span n) downstream p := by
    apply play_finish_eq
    intro u hu
    apply play_sender_eq
    intro v hv _
    have hl : i.val * C.span n + C.span n ≤ v.length := by
      rw [hp] at hu
      exact hu.symm ▸ hv
    exact (dispatch_eq C n i hbits htape v (slot_after C n i v hl)).symm
  rw [hr]
  simpa only [List.append_nil] using
    (play_shift Q send ((C.selectedCode n i).send (b i) (t i)) abort downstream
      p [] (C.span n) (C.span n) (by simp) (fun u => dispatch_local C n b t i p u hp))

private theorem scheduled_switch {a b : Fin (C.count n) → Bool} (i : Fin (C.count n))
    (same : ∀ j, j ≠ i → a j = b j) (hTest : ∀ x, test x ∈ Set.Icc 0 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hide : ClassicalTranscriptBound (copyProtocol C n i) n (ENNReal.ofReal ε)) :
    |scheduled C n Q test a - scheduled C n Q test b| ≤ ε := by
  let split := Equiv.funSplitAt i (Bits (C.senderWidth n))
  let abort := fun u m => test (u, some m)
  let finish := fun u => test (u, none)
  let offset := i.val * C.span n
  let rest := (C.count n - (i.val+1)) * C.span n
  let F (bits : Fin (C.count n) → Bool) (tapes : Fin (C.count n) → Bits (C.senderWidth n)) :=
    play Q (dispatch C n bits tapes) abort (C.count n * C.span n) finish []
  change |mean (F a) - mean (F b)| ≤ _
  rw [← mean_through split.symm (F a), ← mean_through split.symm (F b)]
  rw [← mean_through (Equiv.prodComm _ _) (fun p => F a (split.symm p)),
    ← mean_through (Equiv.prodComm _ _) (fun p => F b (split.symm p))]
  rw [mean_prod, mean_prod]
  apply mean_gap_le
  intro others
  let branch (x : Bits (C.senderWidth n)) := split.symm (x, others)
  let zero : Bits (C.senderWidth n) := fun _ => false
  let base := dispatch C n a (branch zero)
  let downstream := play Q base abort rest finish
  have hat (x : Bits (C.senderWidth n)) : branch x i = x := by
    simp [branch, split, Equiv.funSplitAt_symm_apply]
  have hother (x : Bits (C.senderWidth n)) (j : Fin (C.count n)) (hj : j ≠ i) :
      branch zero j = branch x j := by
    simp [branch, split, Equiv.funSplitAt_symm_apply, hj]
  let localScore (bits : Fin (C.count n) → Bool) (x : Bits (C.senderWidth n)) (p : Transcript) :=
    play (shiftPolicy Q p) ((C.selectedCode n i).send (bits i) x)
      (fun u m => abort (p ++ u) m) (C.span n) (fun u => downstream (p ++ u)) []
  have hlocal (bits : Fin (C.count n) → Bool) (hm : ∀ j, j ≠ i → a j = bits j)
      (x : Bits (C.senderWidth n)) :
      F bits (branch x) = play Q base abort offset (localScore bits x) [] := by
    simpa only [F, base, offset, downstream, rest, abort, finish, localScore, hat] using
      (play_at_slot C n Q test i hm (hother x))
  change |mean (fun x => F a (branch x)) - mean (fun x => F b (branch x))| ≤ _
  simp_rw [hlocal a (fun _ _ => rfl), hlocal b same]
  rw [mean_play_finish, mean_play_finish]
  apply play_gap Q base abort _ _ ε hε offset []
  intro p _
  let localTest : Outcome → ℝ := fun out => match out.2 with
    | none => downstream (p ++ out.1)
    | some m => abort (p ++ out.1) m
  have localRange (out : Outcome) : localTest out ∈ Set.Icc 0 1 := by
    rcases out with ⟨u, _ | m⟩
    · exact play_range Q base abort finish (fun _ _ => hTest _) (fun _ => hTest _) rest _
    · exact hTest _
  exact play_copy_gap (shiftPolicy Q p) (copyProtocol C n i) n localTest localRange hide hε (a i) (b i)

private def mixed (target : Fin (C.componentsPred n + 1))
    (a b : Fin (C.componentsPred n + 1) → Bool) (j : ℕ) (i : Fin (C.count n)) : Bool :=
  if (C.pair n i).1 = target ∧ (C.pair n i).2.val < j then b (C.pair n i).1 else a (C.pair n i).1

private theorem scheduled_hybrid (target : Fin (C.componentsPred n + 1))
    (a b : Fin (C.componentsPred n + 1) → Bool) (same : ∀ j, j ≠ target → a j = b j)
    (testRange : ∀ x, test x ∈ Set.Icc 0 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hide : ∀ j : Fin (C.repetitionsPred n+1),
      ClassicalTranscriptBound (copyProtocol C n ((C.pair n).symm (target,j))) n (ENNReal.ofReal ε)) :
    |scheduled C n Q test (fun i => a (C.pair n i).1) -
      scheduled C n Q test (fun i => b (C.pair n i).1)| ≤ (C.repetitionsPred n+1 : ℕ) * ε := by
  let v j := scheduled C n Q test (mixed C n target a b j)
  have hstart : v 0 = scheduled C n Q test (fun i => a (C.pair n i).1) := by
    unfold v
    congr 1
    funext i
    simp [mixed]
  have hend : v (C.repetitionsPred n+1) = scheduled C n Q test (fun i => b (C.pair n i).1) := by
    unfold v
    congr 1
    funext i
    by_cases ht : (C.pair n i).1 = target
    · simp [mixed, ht, (C.pair n i).2.isLt]
    · simp [mixed, ht, same _ ht]
  rw [← hstart, ← hend]
  suffices hp : ∀ j ≤ C.repetitionsPred n+1, |v 0 - v j| ≤ (j : ℝ)*ε by exact hp _ le_rfl
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    let k : Fin (C.repetitionsPred n+1) := ⟨j, Nat.lt_of_succ_le hj⟩
    let i := (C.pair n).symm (target,k)
    have hsame (x : Fin (C.count n)) (hx : x ≠ i) :
        mixed C n target a b j x = mixed C n target a b (j+1) x := by
      by_cases hc : (C.pair n x).1 = target
      · have hp : (C.pair n x).2.val ≠ j := fun he => hx (by
          apply (C.pair n).injective
          rw [Equiv.apply_symm_apply]
          exact Prod.ext hc (Fin.ext he))
        have hlt : (C.pair n x).2.val < j ↔ (C.pair n x).2.val < j+1 := by omega
        simp only [mixed, hlt]
      · simp [mixed, hc]
    have step : |v j - v (j+1)| ≤ ε :=
      scheduled_switch C n Q test i hsame testRange hε (hide k)
    have prior := ih (Nat.le_of_lt k.isLt)
    have triangle := abs_sub_le (v 0) (v j) (v (j+1))
    push_cast
    linarith only [prior, step, triangle]

private def actual (b : Bool) : ℝ :=
  mean (fun s : Bits (C.protocol.senderCoins n) =>
    play Q (C.protocol.send n b s) (fun t m => test (t, some m)) (C.protocol.rounds n)
      (fun t => test (t, none)) [])

private theorem actual_eq_scheduled (normal : C.normal n = true) (b : Bool) :
    actual C n Q test b = mean (fun other : Bits (C.componentsPred n) =>
      scheduled C n Q test (fun i => honestShares b other (C.pair n i).1)) := by
  let F (s : Bits (C.senderCoins n)) := play Q (C.protocol.send n b s)
    (fun t m => test (t, some m)) (C.protocol.rounds n) (fun t => test (t, none)) []
  change mean F = _
  rw [← mean_through (C.senderTapeEquiv n).symm F, mean_prod]
  apply mean_congr
  intro other
  unfold scheduled
  apply mean_congr
  intro tapes
  let s := (C.senderTapeEquiv n).symm (other,tapes)
  have hother : C.other n s = other := by
    simpa only [Copies.senderTapeEquiv_fst] using congrArg Prod.fst
      ((C.senderTapeEquiv n).apply_symm_apply (other,tapes))
  have htape (i : Fin (C.count n)) : C.senderTape n s i = tapes i := by
    simpa only [Copies.senderTapeEquiv_snd] using congrFun (congrArg Prod.snd
      ((C.senderTapeEquiv n).apply_symm_apply (other,tapes))) i
  simp only [F, Copies.protocol, normal, ite_true]
  apply play_sender_eq
  intro t _ _
  by_cases hi : t.length / C.span n < C.count n
  · simp only [Copies.sendCopy, dispatch, dite_eq_left hi, Copies.share]
    let i : Fin (C.count n) := ⟨t.length / C.span n, hi⟩
    change (C.selectedCode n i).send (honestShares b (C.other n s) (C.pair n i).1)
      (C.senderTape n s i) (C.readCopy n t i) =
      (C.selectedCode n i).send (honestShares b other (C.pair n i).1) (tapes i) (C.readCopy n t i)
    rw [hother, htape]
  · simp only [Copies.sendCopy, dispatch, dite_eq_right hi]

/-- A test on the actual scheduled experiment changes by at most the sum of
the errors of copies in the distinguished component. -/
private theorem actual_gap (normal : C.normal n = true) (target : Fin (C.componentsPred n + 1))
    (testRange : ∀ x, test x ∈ Set.Icc 0 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hide : ∀ j : Fin (C.repetitionsPred n+1),
      ClassicalTranscriptBound (copyProtocol C n ((C.pair n).symm (target,j))) n (ENNReal.ofReal ε)) :
    |actual C n Q test false - actual C n Q test true| ≤ (C.repetitionsPred n+1 : ℕ)*ε := by
  rw [actual_eq_scheduled C n Q test normal false, actual_eq_scheduled C n Q test normal true]
  rw [← mean_through (shareCoupling target) (fun other =>
    scheduled C n Q test (fun i => honestShares true other (C.pair n i).1))]
  apply mean_gap_le
  intro other
  apply scheduled_hybrid C n Q test target _ _ _ testRange hε hide
  intro j hj
  have h := honestShares_coupled target false other j
  simpa only [Bool.not_false, ite_eq_right hj] using h.symm

end Scheduled

/-- Every adaptive classical receiver has hiding error at most one local
bound per repeated copy in a good component of the actual shared sender. -/
theorem transcriptBound (C : Copies) (n : ℕ) (normal : C.normal n = true)
    (target : Fin (C.componentsPred n+1)) {ε : ℝ≥0∞}
    (hide : ∀ j : Fin (C.repetitionsPred n+1),
      ClassicalTranscriptBound (copyProtocol C n ((C.pair n).symm (target,j))) n ε) :
    ClassicalTranscriptBound C.protocol n ((C.repetitionsPred n+1 : ℕ) * ε) := by
  classical
  by_cases htop : ε = ⊤
  · simp [htop, ClassicalTranscriptBound, ENNReal.mul_top]
  intro messages Q U
  let P := C.protocol
  let support := terminalLabels P n Q.receiver
  let d (u : Label P n Q.receiver) :=
    probability P Q.receiver n false u - probability P Q.receiver n true u
  let test (x : Outcome) : ℝ :=
    if ∃ u : Label P n Q.receiver, output u.val = x ∧ 0 ≤ d u then 1 else 0
  have ht (u : Label P n Q.receiver) : test (output u.val) = if 0 ≤ d u then 1 else 0 := by
    unfold test
    congr 1
    apply propext
    constructor
    · rintro ⟨v, hv, hd⟩
      have e : v = u := Subtype.ext (output_injective _ hv)
      exact e ▸ hd
    · exact fun h => ⟨u, rfl, h⟩
  have range (x) : test x ∈ Set.Icc 0 1 := by unfold test; split <;> norm_num
  have gap := actual_gap C n Q test normal target range (ε := ε.toReal) ENNReal.toReal_nonneg (by
    simpa only [ENNReal.ofReal_toReal htop] using hide)
  unfold actual at gap
  rw [mean_play, mean_play, ← Finset.sum_sub_distrib] at gap
  simp_rw [ht, ← sub_mul] at gap
  change |∑ u, d u * (if 0 ≤ d u then 1 else 0)| ≤ _ at gap
  have zd : ∑ u, d u = 0 := by simp only [d, Finset.sum_sub_distrib, sum_probability, sub_self]
  have maxgap (u : Label P n Q.receiver) :
      2 * (d u * (if 0 ≤ d u then 1 else 0)) = |d u| + d u := by
    by_cases h : 0 ≤ d u
    · simp [h, abs_of_nonneg, two_mul]
    · simp [h, abs_of_neg (lt_of_not_ge h)]
  have hsum : 2 * (∑ u, d u * (if 0 ≤ d u then 1 else 0)) = ∑ u, |d u| := by
    rw [Finset.mul_sum]
    simp only [maxgap, Finset.sum_add_distrib, zd, add_zero]
  have hd : (∑ u, |d u|) / 2 ≤ (C.repetitionsPred n+1 : ℕ) * ε.toReal := by
    have h := le_abs_self (∑ u, d u * (if 0 ≤ d u then 1 else 0))
    linarith only [h, gap, hsum]
  let f (u : PublicTrace (↥messages) (P.rounds n)) :=
    |transcriptMass P n messages Q false u - transcriptMass P n messages Q true u|
  have hz (u) (hu : u ∉ support) : f u = 0 := by
    simp [f, Q.mass_off_support P n _ u hu]
  have hsub : ∑ u ∈ U, f u ≤ ∑ u ∈ support, f u := by
    calc
      _ = ∑ u ∈ U ∩ support, f u := by
        symm
        exact Finset.sum_subset Finset.inter_subset_left (fun u hU hu =>
          hz u (fun hs => hu (Finset.mem_inter.mpr ⟨hU, hs⟩)))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => abs_nonneg _)
  have hsu : ∑ u ∈ support, f u = ∑ u, |d u| := by
    rw [← Finset.sum_attach]
    simp [support, f, d, Q.probability]
  have hb : (∑ u : ↥U, f u.val) / 2 ≤ (C.repetitionsPred n+1 : ℕ) * ε.toReal := by
    have lift : (∑ u : ↥U, f u.val) = ∑ u ∈ U, f u := Finset.sum_attach U f
    rw [lift]
    exact (div_le_div_of_nonneg_right (hsub.trans_eq hsu) (by norm_num)).trans hd
  change ENNReal.ofReal ((∑ u : ↥U, f u.val)/2) ≤ _
  exact (ENNReal.ofReal_le_ofReal hb).trans_eq (by rw [
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_toReal htop])

end
end OwfCommit.SharedHiding
