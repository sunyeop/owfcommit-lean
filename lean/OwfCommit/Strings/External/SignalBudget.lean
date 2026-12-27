import OwfCommit.Strings.External.SignalCircuit

/-!
# Accounting for the initial public word

A uniform sender's classical capacity bounds its own reports. The initial
word comes from outside the sender and may be longer. Increasing the
capacity by a generated upper bound covers the first call as well as every
reachable later call, with the same circuit behavior.
-/
namespace OwfCommit.PublicLength.Circuit

open CircuitStringCommitment (Sender Eligible Result Budget fixed_budget)
open FrontierCircuit.Strings (Uniform uniform_iff trial batch play)
open StringCommitment (Public Generated Tape Traffic Legal)
open StackProgramUnary (ones)
open SharedOpening (blankState)
open WordAlgorithmGrowth (Poly)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000
set_option maxRecDepth 2900

variable {P : BitProtocol} {m U : ℕ → ℕ} (A : Sender m)

/-- Add `U n` bits of classical capacity while keeping all commands and
the quantum register unchanged. -/
def reserve (U : ℕ → ℕ) : Sender m := {A with cap := fun n => A.cap n + U n}

theorem reserve_uniform (a : Uniform A) (M : Generated U) : Uniform (reserve A U) := by
  have c := FrontierCircuit.Strings.generated_iff.mp a.cap
  refine ⟨a.width,FrontierCircuit.Strings.generated_iff.mpr
    (WordAlgorithmJoin.plus (ArgumentImplementationJobs.unary_room id) c M),
    ?_,?_,?_,?_,a.ancillas,a.send,a.message,a.next,a.prepare,a.read,a.bit,a.witness,a.accept⟩
  · exact fun n h w => (a.env n h w).trans (Nat.le_add_right _ _)
  · exact fun n h w => (a.sweeps n h w).trans (Nat.le_add_right _ _)
  · exact fun n h w => (a.enabled n h w).trans (Nat.le_add_right _ _)
  · exact fun n h w i => ⟨(a.length n h w i).1.trans (Nat.le_add_right _ _),
      (a.length n h w i).2.trans (Nat.le_add_right _ _)⟩

/-- The larger capacity preserves the entire commitment distribution and
the signed opening gap for every initial word length. -/
theorem reserve_law (P : BitProtocol) (a : Uniform A) (M : Generated U) (n s : ℕ) :
    law P n s (reserve A U) = law P n s A ∧ gap P n s (reserve A U) = gap P n s A := by
  have u := reserve_uniform A a M
  have b := ((uniform_iff A).mp a).uniform.compile
  exact ⟨(compile_preserves_law_and_gap P n s _ u).1.trans
      ((widen_batch P A.compile U n (m n) (([],ones s),blankState 0) b).trans
        (compile_preserves_law_and_gap P n s _ a).1.symm),
    (compile_preserves_law_and_gap P n s _ u).2.trans
      ((widen_input P A.compile U n s b).trans (compile_preserves_law_and_gap P n s _ a).2.symm)⟩

variable {A}

private theorem past (a : Uniform A) (M : Generated U) (n s : ℕ) (hs : s ≤ U n) (i : ℕ) (x : Result A n)
    (hx : x ∈ (batch P A n (([],ones s),blankState 0) i).support) :
    x.1.1.length = i * P.rounds n ∧ Legal P (reserve A U).compile n x.1 := by
  have b := ((uniform_iff A).mp a).uniform
  rw [FrontierCircuit.Strings.batch_eq,CircuitStringCommitment.batch_eq P A n b,
    ← widen_batch P A.compile U n _ _ b.compile] at hx
  have init : Legal P (reserve A U).compile n ([],ones s) := by
    refine ⟨by simp [Traffic],?_⟩
    change (ones s).length ≤ A.cap n + U n
    rw [ones,List.length_replicate]
    exact hs.trans (Nat.le_add_left _ _)
  have z := StringCommitment.many_reach (A := (reserve A U).compile) (P := P)
    (widen_uniform b.compile M) n ([],ones s) i (blankState 0) x init hx
  exact ⟨by simpa using z.1,z.2.1⟩

/-- The enlarged sender has a uniform circuit size bound. For inputs up
to `U n`, every reachable send and finish call satisfies the hypotheses
of that bound. -/
structure Covers (P : BitProtocol) (A : Sender m) (U : ℕ → ℕ) : Prop where
  uniform : Uniform (reserve A U)
  budget : Budget P (reserve A U)
  exact : ∀ n s, law P n s (reserve A U) = law P n s A ∧ gap P n s (reserve A U) = gap P n s A
  send : ∀ n s, s ≤ U n → ∀ (i : Fin (m n)) (j : Fin (P.rounds n))
    (r : Tape P n) (x y : Result A n),
    x ∈ (batch P A n (([],ones s),blankState 0) i.val).support →
    y ∈ (play P A n x r j.val).support →
    Eligible P (reserve A U) ⟨n,x.1.1 ++ y.1.1,y.1.2⟩
  finish : ∀ n s, s ≤ U n → ∀ x ∈ (law P n s A).support,
    Eligible P (reserve A U) ⟨n,x.1.1,x.1.2⟩

theorem covers (ok : Public P) (a : Uniform A) (p : Poly id m) (M : Generated U) :
    Covers P A U := by
  have u := reserve_uniform A a M
  refine ⟨u,fixed_budget ok ((uniform_iff _).mp u) p,reserve_law A P a M,?_,?_⟩
  · intro n s hs i j r x y hx hy
    obtain ⟨L,h,c⟩ := past a M n s hs i.val x hx
    have b := ((uniform_iff A).mp a).uniform
    rw [FrontierCircuit.Strings.play_eq,CircuitStringCommitment.play_eq P A n b,
      ← widen_current P A.compile U n _ _ _ (b.compile.env n)] at hy
    obtain ⟨R,k,d⟩ := StringCommitment.rounds_reach (P := P)
      (widen_uniform b.compile M) n x.1.1 r x.1.2 j.val x.2 y c hy
    refine ⟨⟨?_,d⟩,?_⟩
    · intro z hz
      exact (List.mem_append.mp hz).elim (h z) (k z)
    · simp only [List.length_append,L,R]
      exact (Nat.add_le_add_left j.isLt.le _).trans (by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ i.isLt)
  · intro n s hs x hx
    obtain ⟨L,c⟩ := past (P := P) a M n s hs (m n) x hx
    exact ⟨c,L.le⟩

/-- A polynomial bound on the input length suffices to generate a
capacity that covers all reachable calls. -/
theorem exists_generated_capacity (ok : Public P) (a : Uniform A) (p : Poly id m)
    (q : Poly id U) :
    ∃ W, Generated W ∧ (∀ n, U n ≤ W n) ∧ Covers P A W := by
  obtain ⟨W,M,c⟩ := LengthPool.exists_generated_upper_bound q
  exact ⟨W,M,c,covers ok a p M⟩

end
end OwfCommit.PublicLength.Circuit
