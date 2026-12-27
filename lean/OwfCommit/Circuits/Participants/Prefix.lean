import OwfCommit.Circuits.Participants.PrefixRead

/-!
# Preprocessing a bounded NAND input on a clock indexed by the public size

The processor accepts `h ++ pack n w`, with an arbitrary suffix `w`. The
single finite table first reads the tag and unary size, then computes its
limit from that size, and finally forwards `pack n (input.take limit)`.
The first pass leaves the suffix on the source stack. The second pass
consumes at most the limit, so the budget does not use the suffix length.
-/
namespace OwfCommit.CircuitPrefix

open UniformWordMachine (Machine Program)
open StackProgramCode StackProgramUnary StackProgramCompose
open StackProgramLower (init)
open WordAlgorithmFinite (lower_nat)
open WordAlgorithmPair (pack pack_len)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits fit)
local infixr:62 " ▷ₛ " => StackProgramCode.seq
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

def front (d : ℕ) (B : Proc) : Proc := prepare d ▷ₛ B ▷ₛ emitPrefix

def charge (d n t m : ℕ) : ℕ := 4*d + 10*n + 8 + (t + (3*m + 1))

/-- The final source stack still holds the uninspected suffix of the
second pass. In particular there is no call that drains the entire input. -/
theorem front_run {n t m : ℕ} {B : Proc}
    (clock : ∀ σ : Mem, σ 2 = ones n → Vacant σ 3 → Runs B σ (wr σ 2 (ones m)) [] t)
    (h w : Word) :
    let z := h ++ pack n w
    Runs (front h.length B) (init 0 z) (row (z.drop m) [] [] [])
      (pack n (z.take m)) (charge h.length n t m) := by
  let z := h ++ pack n w
  have limit := clock (row z [] (ones n) []) rfl (free z [] (ones n))
  rw [set_cap] at limit
  have run := (prepare_run n h w).thenDo (limit.thenDo (emitPrefix_run m z))
  simpa only [pack,front,charge,z,List.append_assoc,List.nil_append,List.cons_append] using run

/-- Any uniformly generated limit is allowed. It also bounds each output
prefix, including when the tag or the unary header itself is clipped. -/
theorem preprocess (d : ℕ) {limit : ℕ → ℕ}
    (generate : Computes id (digits id) (digits limit)) :
    ∃ A : Machine, ∀ n (h w : Word), h.length = d →
      let z := h ++ pack n w
      Outputs A n z (pack n (z.take (limit n))) := by
  have input : Fits (id : ℕ → ℕ) (digits id) := fit.mpr (self _)
  have count := WordAlgorithmJoin.size input generate
  obtain ⟨t,pt,act⟩ := generate
  obtain ⟨B,go⟩ := act 2 3 (by decide)
  have cost : Poly id (fun n => charge d n (t n) (limit n) + 1) :=
    ((((const id (4*d)).add ((const id 10).mul (self id))).add (const id 8)).add
      (pt.add (((const id 3).mul count).add (const id 1)))).add (const id 1)
  obtain ⟨c,k,bound⟩ := cost
  obtain ⟨P,lower⟩ := lower_nat (front d B)
  refine ⟨⟨P,c,k⟩,?_⟩
  intro n h w len z
  have run := front_run (n := n) (t := t n) (m := limit n) (B := B) (go n) h w
  rw [len] at run
  obtain ⟨result,ok,out⟩ := lower run
  exact ⟨result,P.run_more_fuel ok (bound n),out⟩

/-- Composing with the second machine only requires successful execution
on the clipped inputs. This permits empty and malformed clipped payloads. -/
theorem feed (d : ℕ) {limit : ℕ → ℕ}
    (generate : Computes id (digits id) (digits limit)) (M : Machine) :
    ∃ C : Machine, ∀ n (h w out : Word), h.length = d →
      let z := h ++ pack n w
      Outputs M n (pack n (z.take (limit n))) out → Outputs C n z out := by
  obtain ⟨A,first⟩ := preprocess d generate
  obtain ⟨C,together⟩ := compose A M
  refine ⟨C,?_⟩
  intro n h w out len z second
  apply together (first n h w len)
  obtain ⟨a,ok,value⟩ := second
  have room : n ≤ (pack n (z.take (limit n))).length := by rw [pack_len]; omega
  exact ⟨a,M.program.run_more_fuel ok (monotone M room),value⟩

theorem compile_generated (d : ℕ) {limit : ℕ → ℕ}
    (generate : Computes id (digits id) (digits limit)) (f : ℕ → Word → Word)
    (body : ∃ M : Machine, ∀ n (w : Word), w.length ≤ limit n → Outputs M n (pack n w) (f n w)) :
    ∃ M : Machine, ∀ n (h w : Word), h.length = d →
      let z := h ++ pack n w
      Outputs M n z (f n (z.take (limit n))) := by
  obtain ⟨M,run⟩ := body
  obtain ⟨C,pass⟩ := feed d generate M
  exact ⟨C,fun n h w len => pass n h w _ len (run n _ (List.length_take_le ..))⟩

/-- The finite control is independent of the tag contents, the public
size and the suffix. The tag length is fixed at compilation. -/
theorem compile_tag (d c k : ℕ) (f : ℕ → Word → Word)
    (body : ∃ M : Machine, ∀ n (w : Word), w.length ≤ c*(n+1)^k →
      Outputs M n (pack n w) (f n w)) :
    ∃ M : Machine, ∀ n (h w : Word), h.length = d →
      let z := h ++ pack n w
      Outputs M n z (f n (z.take (c*(n+1)^k))) := by
  have input : Fits (id : ℕ → ℕ) (digits id) := fit.mpr (self _)
  have gen : Computes id (digits id) (digits fun n => c*(n+1)^k) :=
    WordAlgorithmMul.fuel input (identity _ _) c k
  exact compile_generated d gen f body

/-- The two-bit tag used by all graph-prover request types. -/
theorem compile (c k : ℕ) (f : ℕ → Word → Word)
    (body : ∃ M : Machine, ∀ n (w : Word), w.length ≤ c*(n+1)^k →
      Outputs M n (pack n w) (f n w)) :
    ∃ M : Machine, ∀ n (h w : Word), h.length = 2 →
      let z := h ++ pack n w
      Outputs M n z (f n (z.take (c*(n+1)^k))) :=
  compile_tag 2 c k f body

end OwfCommit.CircuitPrefix
