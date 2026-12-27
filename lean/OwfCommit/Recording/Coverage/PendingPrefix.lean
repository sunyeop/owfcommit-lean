import OwfCommit.Binding.PrivateStopping

/-! Full prefix laws before revealing the selected key or branch. The
pending row includes earlier private lists, the exact sender posterior,
and the absorbing abort outcome. -/
namespace OwfCommit.PendingPrefix

open PrefixExecution ProverInstruments NativeSenderOpening TwoPhaseCommitment
open PrivateStopping KeyInjection BranchExecution PublicHashKey
open scoped Classical
noncomputable section

variable {C : Circuit} (D : Recording C) (A : Schedule) (n : ℕ) (R : PublicStop.Rule)
variable (choose : Predicate D A n) (active : Active A n)

private abbrev P := R.protocol A.copies.protocol
private abbrev F (tape : Tape A n) := pruned D A n R choose tape active

/-- Every live pending row has its actual clock, a valid public history, and
all receiver replies generated from the original tape. -/
theorem supported (tape : Tape A n) (j : ℕ) {p : Row D}
    (hs : some p ∈ ((F D A n R choose active tape).run j).support) :
    p.transcript.length = j ∧ SenderKey.Answered (P A R) n tape p.transcript ∧
      R.valid n p.transcript = true := by
  induction j generalizing p with
  | zero =>
    change some p ∈ ((PMF.pure (first D)).map some).support at hs
    rw [PMF.pure_map, PMF.mem_support_pure_iff] at hs
    obtain rfl := Option.some.inj hs
    exact ⟨rfl, fun k h => (Nat.not_lt_zero k h).elim, rfl⟩
  | succ j ih =>
    obtain ⟨prior, hp, hm⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
    rcases prior with _ | q
    · simp [Process.advance] at hm
    · change some p ∈ ((emit D j q).map (fun o => keep D (next D A n R choose tape j q o active))).support at hm
      obtain ⟨out, _, eq⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
      rcases out with _ | e
      · cases eq
      · obtain ⟨clock, replies, _⟩ := ih hp
        let r := wire A n R tape q.transcript e.digest
        let t := q.transcript ++ [(e.digest,r)]
        have physical : answer D n R q.transcript e r =
            if R.valid n t then some ⟨t,e.control,e.state,e.memory⟩ else none := rfl
        change keep D ((answer D n R q.transcript e r).map
          (fun q' => (q', gate D A n choose j q.transcript e r active))) = some p at eq
        rw [physical] at eq
        split at eq
        · rename_i valid
          simp only [Option.map_some, keep] at eq
          split at eq
          · obtain rfl := Option.some.inj eq
            exact ⟨by simp [t,clock], replies.exchange e.digest, valid⟩
          · contradiction
        · simp [keep] at eq

private theorem map_finite {X Y : Type} (μ : PMF X) (f : X → Y) (h : μ.support.Finite) :
    (μ.map f).support.Finite := by
  rw [PMF.support_map]
  exact h.image _

/-- The private recording and sender action both have finitely many
outcomes, even when the memory type itself is infinite. -/
theorem emit_finite (j : ℕ) (p : Row D) : (emit D j p).support.Finite := finite_emissions D j p

/-- Every pending prefix has finite support, including its abort outcome. -/
theorem finite (tape : Tape A n) (j : ℕ) :
    ((F D A n R choose active tape).run j).support.Finite := by
  induction j with
  | zero =>
    simp only [Process.run, pruned, PMF.pure_map, PMF.support_pure]
    exact Set.finite_singleton _
  | succ j ih =>
    rw [Process.run, PMF.support_bind]
    apply ih.biUnion
    rintro (_ | p) _
    · rw [Process.advance, PMF.support_pure]
      exact Set.finite_singleton _
    · exact map_finite _ _ (emit_finite D j p)

/-- Identical replies before this clock give the same full pending law.
Earlier recording and prior-hit filters are included in the equality. -/
theorem run_congr_before (tape other : Tape A n) (j : ℕ)
    (same : ∀ t, t.length < j → ∀ m, wire A n R tape t m = wire A n R other t m) :
    (F D A n R choose active tape).run j = (F D A n R choose active other).run j := by
  induction j with
  | zero => simp only [Process.run, pruned]
  | succ j ih =>
    let B := F D A n R choose active tape
    let G := F D A n R choose active other
    let μ := B.run j
    have prefixLaw : μ = G.run j := ih fun t early => same t (early.trans (Nat.lt_succ_self j))
    change μ.bind (B.advance j) = (G.run j).bind (G.advance j)
    rw [← prefixLaw]
    apply (PMF.bindOnSupport_eq_bind μ (B.advance j)).symm.trans
    refine Eq.trans ?_ (PMF.bindOnSupport_eq_bind μ (G.advance j))
    apply congrArg (PMF.bindOnSupport μ)
    funext o hs
    rcases o with _ | p
    · simp only [Process.advance]
    · have clock := (supported D A n R choose active tape j hs).1
      change (emit D j p).map (fun out => keep D (next D A n R choose tape j p out active)) =
        (emit D j p).map (fun out => keep D (next D A n R choose other j p out active))
      congr 1
      funext out
      rcases out with _ | e
      · rfl
      · have early : p.transcript.length < j+1 := by rw [clock]; exact Nat.lt_succ_self _
        simp only [next, same _ early]

/-- The complete pending row, including private lists and posterior, does
not depend on the selected key at or before its publication clock. -/
theorem run_before_key (normal : A.normal n = true) (i : Fin (A.copies.count n))
    (key other : Bits (A.setup n).keyWidth) (z : Rest A n i) (j : ℕ)
    (early : j ≤ PreKeyExecution.boundary A n i) :
    (F D A n R choose active (inject A n i key z)).run j =
      (F D A n R choose active (inject A n i other z)).run j := by
  apply run_congr_before
  exact fun t ht => PreKeyExecution.reply_before A n i R normal key other z t (ht.trans_le early)

/-- The full pending law before the physical branch answer is independent
of the selected branch bit at fixed key and all other coins. -/
theorem run_before_branch (normal : A.normal n = true) (i : Fin (A.copies.count n))
    (b c : Bool) (z : Coins A n i) (j : ℕ) (early : j ≤ answerAt A n i) :
    (F D A n R choose active (force A n i b z)).run j =
      (F D A n R choose active (force A n i c z)).run j := by
  apply run_congr_before
  intro t ht m
  exact BranchExecution.reply_before A n i R normal z b c t (ht.trans_le early) m

/-- The actual pending pre-key law with a dummy selected key. The private
row retains the original probabilities for the remaining tape. -/
def pendingBefore (i : Fin (A.copies.count n)) (z : Rest A n i) (active : Active A n) :
    PMF (Option (Row D)) :=
  (pruned D A n R choose (inject A n i (fun _ => false) z) active).run (PreKeyExecution.boundary A n i)

theorem before_eq (normal : A.normal n = true) (i : Fin (A.copies.count n)) (tape : Tape A n) :
    (F D A n R choose active tape).run (PreKeyExecution.boundary A n i) =
      pendingBefore D A n R choose i (layout A n i tape).2 active := by
  have pair := (layout A n i).symm_apply_apply tape
  change inject A n i (layout A n i tape).1 (layout A n i tape).2 = tape at pair
  have same := run_before_key D A n R choose active normal i
    (layout A n i tape).1 (fun _ => false) (layout A n i tape).2 _ le_rfl
  rw [pair] at same
  exact same

/-- Keep the pending prefix and perform any first-stage measurement before
choosing the external key. The same remaining tape is used for continuation. -/
theorem replay_key {X Y : Type} (normal : A.normal n = true) (i : Fin (A.copies.count n))
    (save : Rest A n i → Option (Row D) → PMF X) (after : X → Tape A n → PMF Y) :
    ((PMF.uniformOfFintype (Tape A n)).bind fun tape =>
      ((F D A n R choose active tape).run (PreKeyExecution.boundary A n i)).bind fun row =>
        (save (layout A n i tape).2 row).bind fun x => after x tape) =
      (PMF.uniformOfFintype (Rest A n i)).bind fun z =>
        (pendingBefore D A n R choose i z active).bind fun row =>
          (save z row).bind fun x =>
            (PMF.uniformOfFintype (Bits (A.setup n).keyWidth)).bind fun key => after x (inject A n i key z) := by
  simp_rw [before_eq D A n R choose active normal i]
  simpa only [PMF.bind_bind] using
    (KeyInjection.replay A n i (fun z => (pendingBefore D A n R choose i z active).bind (save z)) after)

/-- Causal key replay specialized to the native shifted target-hash key. -/
theorem replay_native {d : ℕ → ℕ} {H : NativeTargetHash.Family} (I : Index H) (f : FunctionFamily d)
    {X Y : Type} (normal : (ProtocolGrid.schedule I.wire f).normal n = true)
    (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n))
    (choose : Predicate D (ProtocolGrid.schedule I.wire f) n)
    (active : Active (ProtocolGrid.schedule I.wire f) n)
    (save : Rest (ProtocolGrid.schedule I.wire f) n i → Option (Row D) → PMF X)
    (after : X → Tape (ProtocolGrid.schedule I.wire f) n → PMF Y) :
    ((PMF.uniformOfFintype (Tape (ProtocolGrid.schedule I.wire f) n)).bind fun tape =>
      ((pruned D (ProtocolGrid.schedule I.wire f) n R choose tape active).run
        (PreKeyExecution.boundary (ProtocolGrid.schedule I.wire f) n i)).bind fun row =>
          (save (layout (ProtocolGrid.schedule I.wire f) n i tape).2 row).bind fun x => after x tape) =
      (PMF.uniformOfFintype (Rest (ProtocolGrid.schedule I.wire f) n i)).bind fun z =>
        (pendingBefore D (ProtocolGrid.schedule I.wire f) n R choose i z active).bind fun row =>
          (save z row).bind fun x => (Index.keys H n).bind fun key =>
            after x (inject (ProtocolGrid.schedule I.wire f) n i (send I f n key) z) := by
  rw [replay_key D (ProtocolGrid.schedule I.wire f) n R choose active normal i save after]
  simp only [← send_law I f n, PMF.bind_map, Function.comp_def]

/-- Draw the fair branch bit after any emission measurement on the actual
pending row. The key and every earlier receiver coin remain fixed. -/
theorem replay_branch {X Y : Type} (normal : A.normal n = true) (i : Fin (A.copies.count n))
    (save : Coins A n i → Option (Row D) → PMF X) (after : X → Tape A n → PMF Y) :
    ((PMF.uniformOfFintype (Tape A n)).bind fun tape =>
      ((F D A n R choose active tape).run (answerAt A n i)).bind fun row =>
        (save (coinLayout A n i tape).2 row).bind fun x => after x tape) =
      (PMF.uniformOfFintype (Coins A n i)).bind fun z =>
        ((F D A n R choose active (force A n i false z)).run (answerAt A n i)).bind fun row =>
          (save z row).bind fun x =>
            (PMF.uniformOfFintype Bool).bind fun b => after x (force A n i b z) := by
  rw [← PermutationDecoder.map_uniform (coinLayout A n i).symm, PMF.bind_map,
    NativeTape.Reader.uniform_pair, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def, Equiv.apply_symm_apply, force_is_layout]
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool) (PMF.uniformOfFintype (Coins A n i))]
  congr 1
  funext z
  simp_rw [run_before_branch D A n R choose active normal i _ false z _ le_rfl]
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool) ((F D A n R choose active (force A n i false z)).run _)]
  congr 1
  funext row
  exact PMF.bind_comm _ _ _

/-- Resume the actual pruned interaction at a fixed clock and row. -/
def suffix (tape : Tape A n) (j : ℕ) (row : Option (Row D)) : ℕ → PMF (Option (Row D))
  | 0 => PMF.pure row
  | k+1 => (suffix tape j row k).bind ((F D A n R choose active tape).advance (j+k))

theorem run_split (tape : Tape A n) (j k : ℕ) :
    (F D A n R choose active tape).run (j+k) =
      ((F D A n R choose active tape).run j).bind (fun row => suffix D A n R choose active tape j row k) := by
  induction k with
  | zero => simp [suffix, PMF.bind_pure]
  | succ k ih =>
    rw [Nat.add_succ, Process.run, ih, PMF.bind_bind]
    rfl

/-- Replay a measured pending prefix before a fresh key, then run the same
suffix with its measured posterior, earlier lists, and remaining coins. -/
theorem replay_key_suffix {X : Type} (normal : A.normal n = true) (i : Fin (A.copies.count n))
    (measure : Option (Row D) → PMF (X × Option (Row D))) (k : ℕ) :
    let cut := PreKeyExecution.boundary A n i
    ((PMF.uniformOfFintype (Tape A n)).bind fun tape =>
      ((F D A n R choose active tape).run cut).bind fun row =>
        (measure row).bind fun (x,p) =>
          (suffix D A n R choose active tape cut p k).map fun terminal => (x,tape,terminal)) =
      (PMF.uniformOfFintype (Rest A n i)).bind fun z =>
        (pendingBefore D A n R choose i z active).bind fun row =>
          (measure row).bind fun (x,p) =>
            (PMF.uniformOfFintype (Bits (A.setup n).keyWidth)).bind fun key =>
              let tape := inject A n i key z
              (suffix D A n R choose active tape cut p k).map fun terminal => (x,tape,terminal) := by
  exact replay_key D A n R choose active normal i (fun _ => measure)
    (fun (x,p) tape => (suffix D A n R choose active tape (PreKeyExecution.boundary A n i) p k).map
      fun terminal => (x,tape,terminal))

end
end OwfCommit.PendingPrefix
