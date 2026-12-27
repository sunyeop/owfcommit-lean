import OwfCommit.Circuits.Participants.BitPrefixTag

/-!
# A polynomial front end for all five bit-sender query types

Only the width of a possible binary round address is bounded here.
History, control, and appended measurement fields may have arbitrary
length. The machine never needs to generate the bound on the address.
-/
namespace OwfCommit.CircuitBitPrefix

open UniformWordMachine (Machine)
open StackProgramCode StackProgramUnary StackProgramCopy
open StackProgramCompose
open StackProgramLower (init)
open WordAlgorithmFinite (lower_nat)
open WordAlgorithmPair (pack pack_len split_run)
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmMove
open WordAlgorithmJoin (digits fit)
open CircuitPrefix (row src cap set_src set_size set_cap set_tag initial free
  emitPrefix emitPrefix_run)
local infixr:62 " ▷ₛ " => StackProgramCode.seq
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def Frame (width n : ℕ) (z : Word) : Prop :=
  ∃ h w, z = h ++ pack n w ∧ Header width h

theorem Frame.append {B n : ℕ} {z : Word} (frame : Frame B n z) (w : Word) :
    Frame B n (z ++ w) := by
  obtain ⟨h,u,rfl,ok⟩ := frame
  exact ⟨h,u ++ w,by simp [pack,List.append_assoc],ok⟩

def restore : Proc :=
  move 0 1 ▷ₛ copy 1 4 2 ▷ₛ put 0 false ▷ₛ printBack 1 0 ▷ₛ out ℕ false ▷ₛ reverseOnto 3 0

/-- Recover the size, both for the limit computation and the output, and
put the saved tag and binary address back in front of the unary field. -/
theorem restore_run (n : ℕ) (h w : Word) :
    Runs restore (row (pack n w) [] [] h.reverse)
      (row (h ++ pack n w) [] (ones n) []) (pack n []) (2*h.length+10*n+7) := by
  have b := split_run (σ := row (pack n w) [] [] h.reverse)
    (s := 0) (k := 1) (n := n) (t := w) (by decide) rfl rfl
  rw [set_src,set_size] at b
  have c := copy_run (σ := row w (ones n) [] h.reverse)
    (s := 1) (a := 4) (b := 2) (n := n) (by decide) (by decide) (by decide) rfl rfl
  rw [cap,List.append_nil,set_cap] at c
  have e := put_run (row w (ones n) (ones n) h.reverse) 0 false
  change Runs _ _ (wr (row w (ones n) (ones n) h.reverse) 0 (false::w)) _ _ at e
  rw [set_src] at e
  have f := print_run (σ := row (false::w) (ones n) (ones n) h.reverse)
    (s := 1) (a := 0) (n := n) (by decide) rfl
  rw [src,set_size,set_src] at f
  have g := out_run (row (pack n w) [] (ones n) h.reverse) false
  have j := reverse_run (σ := row (pack n w) [] (ones n) h.reverse)
    (s := 3) (a := 0) (x := h.reverse) (by decide) rfl
  rw [src,List.length_reverse,List.reverse_reverse,set_tag,set_src] at j
  exact (b.thenDo (c.thenDo (e.thenDo (f.thenDo (g.thenDo j))))).weaken (by omega)

def front (B : Proc) : Proc := parse ▷ₛ restore ▷ₛ B ▷ₛ emitPrefix

def charge (width n t m : ℕ) := 14*width+10*n+26+(t+(3*m+1))

theorem front_run {width n t m : ℕ} {B : Proc} {z : Word} (frame : Frame width n z)
    (clock : ∀ σ : Mem, σ 2 = ones n → Vacant σ 3 → Runs B σ (wr σ 2 (ones m)) [] t) :
    Runs (front B) (init 0 z) (row (z.drop m) [] [] [])
      (pack n (z.take m)) (charge width n t m) := by
  obtain ⟨h,w,rfl,head⟩ := frame
  obtain ⟨len,read⟩ := head.bounds (pack n w)
  let z := h ++ pack n w
  have limit := clock (row z [] (ones n) []) rfl (free z [] (ones n))
  rw [set_cap] at limit
  have run := read.thenDo ((restore_run n h w).thenDo (limit.thenDo (emitPrefix_run m z)))
  have enough : 10*width+11+(2*h.length+10*n+7+(t+(3*m+1))) ≤ charge width n t m := by
    unfold charge
    omega
  simpa only [initial,pack,front,z,List.append_assoc,List.nil_append,List.cons_append]
    using run.weaken enough

/-- A fixed table dispatches all the query shapes. The address bound
affects only the worst-case polynomial clock. -/
theorem preprocess {width limit : ℕ → ℕ}
    (bound : Poly id width) (generate : Computes id (digits id) (digits limit)) :
    ∃ A : Machine, ∀ n z, Frame (width n) n z →
      Outputs A n z (pack n (z.take (limit n))) := by
  have input : Fits (id : ℕ → ℕ) (digits id) := fit.mpr (self _)
  have count := WordAlgorithmJoin.size input generate
  obtain ⟨t,pt,act⟩ := generate
  obtain ⟨B,go⟩ := act 2 3 (by decide)
  have cost : Poly id (fun n => charge (width n) n (t n) (limit n) + 1) :=
    (((((const id 14).mul bound).add ((const id 10).mul (self id))).add (const id 26)).add
      (pt.add (((const id 3).mul count).add (const id 1)))).add (const id 1)
  obtain ⟨c,k,budget⟩ := cost
  obtain ⟨P,lower⟩ := lower_nat (front B)
  refine ⟨⟨P,c,k⟩,?_⟩
  intro n z frame
  obtain ⟨answer,ok,out⟩ := lower (front_run (t := t n) (m := limit n) (B := B) frame (go n))
  exact ⟨answer,P.run_more_fuel ok (budget n),out⟩

theorem compile_width {width limit : ℕ → ℕ}
    (bound : Poly id width) (generate : Computes id (digits id) (digits limit))
    (f : ℕ → Word → Word)
    (body : ∃ M : Machine, ∀ n (w : Word), w.length ≤ limit n → Outputs M n (pack n w) (f n w)) :
    ∃ M : Machine, ∀ n z, Frame (width n) n z → Outputs M n z (f n (z.take (limit n))) := by
  obtain ⟨A,first⟩ := preprocess bound generate
  obtain ⟨M,second⟩ := body
  obtain ⟨C,together⟩ := compose A M
  refine ⟨C,?_⟩
  intro n z frame
  apply together (first n z frame)
  obtain ⟨a,ok,value⟩ := second n (z.take (limit n)) (List.length_take_le ..)
  have room : n ≤ (pack n (z.take (limit n))).length := by rw [pack_len]; omega
  exact ⟨a,M.program.run_more_fuel ok (monotone M room),value⟩

end OwfCommit.CircuitBitPrefix
