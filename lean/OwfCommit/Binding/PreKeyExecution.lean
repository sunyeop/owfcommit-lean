import OwfCommit.Hashing.KeyInjection

/-! The scheduled honest receiver does not use the selected key until the
first mask of that copy. This remains true for an adaptive private-state
sender interacting with the actual public-stop protocol. -/
namespace OwfCommit.PreKeyExecution

open TwoPhaseCommitment SharedCommitment KeyInjection
open scoped Classical
noncomputable section

variable (A : Schedule) (n : ℕ) (i : Fin (A.copies.count n))

/-- Number of completed exchanges when the selected key can first appear. -/
def boundary : ℕ := i.val * A.copies.span n + A.firstRounds n

/-- The padded public-stop receiver replies identically on all earlier
copies and the first-phase exchanges of the selected copy. -/
theorem reply_before (R : PublicStop.Rule) (normal : A.normal n = true)
    (key other : Bits (A.setup n).keyWidth) (z : Rest A n i)
    (t : Transcript) (early : t.length < boundary A n i) (m : Message) :
    (R.protocol A.copies.protocol).reply n (inject A n i key z) t m =
      (R.protocol A.copies.protocol).reply n (inject A n i other z) t m := by
  have fit : A.firstRounds n < A.copies.span n := by
    change A.firstRounds n < A.firstRounds n + 3 + A.secondRounds n + 1
    omega
  have spanPos : 0 < A.copies.span n := Nat.zero_lt_succ _
  let slot := t.length / A.copies.span n
  have earlierSlot : slot < i.val+1 := by
    apply (Nat.div_lt_iff_lt_mul spanPos).2
    rw [Nat.succ_mul]
    unfold boundary at early
    omega
  let j : Fin (A.copies.count n) := ⟨slot,earlierSlot.trans_le i.isLt⟩
  let pre := t.take (j.val * A.copies.span n)
  let tail := t.drop (j.val * A.copies.span n)
  have cut : j.val * A.copies.span n ≤ t.length := Nat.div_mul_le_self _ _
  have preLen : pre.length = j.val * A.copies.span n := by
    rw [List.length_take, Nat.min_eq_left cut]
  have tailLen : tail.length = t.length % A.copies.span n := by
    rw [List.length_drop]
    have mod := Nat.mod_add_div t.length (A.copies.span n)
    rw [Nat.mul_comm] at mod
    change t.length % A.copies.span n + j.val * A.copies.span n = t.length at mod
    omega
  have split : pre ++ tail = t := List.take_append_drop _ _
  by_cases same : j = i
  · have offset : pre.length = i.val * A.copies.span n := by simpa only [same] using preLen
    have inside : tail.length < A.firstRounds n := by
      rw [← split, List.length_append, offset, boundary] at early
      omega
    simpa only [split] using before_key A n i R normal key z pre tail offset inside m other
  · have inside : tail.length < A.copies.span n := tailLen ▸ Nat.mod_lt _ spanPos
    simpa only [split] using other_reply A n i R normal key z j same pre tail preLen inside m other

/-- An adaptive sender's private state persists across both public and
private actions. A `none` message stops the sender, retaining its state. -/
structure Machine (Private : Type*) where
  initial : PMF Private
  send : Transcript → Private → PMF (Option Message × Private)
  receive : Transcript → Message → Message → Private → PMF Private

structure Snapshot (Private : Type*) where
  history : Transcript
  privateState : Private
  senderLive : Bool

namespace Machine

variable {Private : Type*} (M : Machine Private)
variable (live : Transcript → Bool) (reply : Transcript → Message → Message)

def step (s : Snapshot Private) : PMF (Snapshot Private) :=
  if s.senderLive && live s.history then
    (M.send s.history s.privateState).bind fun (out,st) =>
      match out with
      | none => PMF.pure ⟨s.history,st,false⟩
      | some msg =>
          let answer := reply s.history msg
          (M.receive s.history msg answer st).map fun st' => ⟨s.history ++ [(msg,answer)],st',true⟩
  else PMF.pure s

def run : ℕ → PMF (Snapshot Private)
  | 0 => M.initial.map fun st => ⟨[],st,true⟩
  | k+1 => (run k).bind (M.step live reply)

private theorem length_step {s out : Snapshot Private} (supported : out ∈ (M.step live reply s).support) :
    out.history.length ≤ s.history.length+1 := by
  by_cases ongoing : (s.senderLive && live s.history) = true
  · rw [step, ite_eq_left ongoing] at supported
    obtain ⟨⟨o,st⟩,_,h⟩ := (PMF.mem_support_bind_iff _ _ _).mp supported
    cases o with
    | none =>
        have eq : out = ⟨s.history,st,false⟩ := (PMF.mem_support_pure_iff _ _).mp h
        simp [eq]
    | some msg =>
        obtain ⟨st',_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
        simp
  · rw [step, ite_eq_right ongoing] at supported
    have eq : out = s := (PMF.mem_support_pure_iff _ _).mp supported
    simp [eq]

theorem length_run (k : ℕ) {s : Snapshot Private} (supported : s ∈ (M.run live reply k).support) :
    s.history.length ≤ k := by
  induction k generalizing s with
  | zero =>
      obtain ⟨st,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp supported
      simp
  | succ k ih =>
      obtain ⟨prior,hPrior,hStep⟩ := (PMF.mem_support_bind_iff _ _ _).mp supported
      exact (M.length_step live reply hStep).trans (Nat.succ_le_succ (ih hPrior))

private theorem bind_eq_on_support {X Y : Type*} (pmf : PMF X) {f g : X → PMF Y}
    (pointwise : ∀ x ∈ pmf.support, f x = g x) : pmf.bind f = pmf.bind g := by
  calc
    _ = pmf.bindOnSupport (fun x _ => f x) := (PMF.bindOnSupport_eq_bind pmf f).symm
    _ = pmf.bindOnSupport (fun x _ => g x) := by
      congr 1
      exact funext fun x => funext (pointwise x)
    _ = _ := PMF.bindOnSupport_eq_bind pmf g

theorem run_congr_before (other : Transcript → Message → Message) (k : ℕ)
    (pointwise : ∀ t, t.length < k → ∀ m, reply t m = other t m) :
    M.run live reply k = M.run live other k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have prior := ih fun t ht => pointwise t (lt_trans ht (Nat.lt_succ_self k))
      simp only [run, prior]
      apply bind_eq_on_support
      intro s supported
      have length := M.length_run live other k supported
      have same : reply s.history = other s.history := funext (pointwise _ (Nat.lt_succ_of_le length))
      simp only [step, same]

end Machine

variable {Private : Type*} (M : Machine Private)

/-- The full public transcript and private sender state have the same law
for every selected key up to the boundary. Passing `R.valid n` halts at the
first invalid exchange. Passing a constant true predicate keeps clock padding. -/
theorem run_before (R : PublicStop.Rule) (normal : A.normal n = true)
    (live : Transcript → Bool) (key other : Bits (A.setup n).keyWidth) (z : Rest A n i)
    (k : ℕ) (early : k ≤ boundary A n i) :
    M.run live ((R.protocol A.copies.protocol).reply n (inject A n i key z)) k =
      M.run live ((R.protocol A.copies.protocol).reply n (inject A n i other z)) k := by
  apply M.run_congr_before
  exact fun t ht => reply_before A n i R normal key other z t (ht.trans_le early)

/-- Under the actual uniform receiver tape, the selected key is an
independent uniform factor of the prefix law, even with the remaining coins
and the sender's complete private state retained. -/
theorem uniform_preKey_law (R : PublicStop.Rule) (normal : A.normal n = true)
    (live : Transcript → Bool) (fixed : Bits (A.setup n).keyWidth)
    (k : ℕ) (early : k ≤ boundary A n i) :
    ((PMF.uniformOfFintype (Tape A n)).bind fun tape =>
      (M.run live ((R.protocol A.copies.protocol).reply n tape) k).map
        fun endState => ((layout A n i tape).1,(layout A n i tape).2,endState)) =
      (PMF.uniformOfFintype (Bits (A.setup n).keyWidth)).bind (fun key =>
        (PMF.uniformOfFintype (Rest A n i)).bind fun z =>
          (M.run live ((R.protocol A.copies.protocol).reply n (inject A n i fixed z)) k).map
            fun endState => (key,z,endState)) := by
  have eq := PermutationDecoder.map_uniform (layout A n i).symm
  rw [← eq, PMF.bind_map, NativeTape.Reader.uniform_pair]
  simp only [PMF.bind_bind, PMF.bind_map]
  congr 1
  funext key
  congr 1
  funext z
  change (M.run live ((R.protocol A.copies.protocol).reply n (inject A n i key z)) k).map
    (fun endState => ((layout A n i (inject A n i key z)).1,
      (layout A n i (inject A n i key z)).2,endState)) = _
  have labels : layout A n i (inject A n i key z) = (key,z) :=
    (layout A n i).apply_symm_apply (key,z)
  rw [labels, run_before A n i M R normal live key fixed z k early]

end
end OwfCommit.PreKeyExecution
