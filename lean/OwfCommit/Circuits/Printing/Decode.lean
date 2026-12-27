import OwfCommit.Circuits.Printing.Box
import OwfCommit.Circuits.Printing.Format

/-!
# One classical observer for both kinds of requests

The observer computes a public window and a measurement width from the
security parameter. A short query leaves the measurement intact. Once
the query fills the window, a further truncation beyond the window plus
the encoded width preserves both the clipped query and the blank answer
field. These facts hold before any probability distribution is chosen.
-/
namespace OwfCommit.PrintedCircuit.Static.Window.Box

open AdaptiveSender (input fits limit_computes)
open CircuitDefer (Queries)
open CircuitFeedforward (poly_iff)
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmJoin (digits)
open WordAlgorithmBit (byBit)
open WordAlgorithmSlice (take)
open GateArithmeticPacket (cat)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 3100

variable {q : ℕ → ℕ} (B : Box q) (f : Mode)

private def point (n : ℕ) (z : Message) : B.Domain :=
  ⟨n, f.prefix (B.window n) (B.slots n) z, f.prefix_bound _ _ _⟩

def read (n : ℕ) (z : Message) : Message :=
  if f.test z then B.first n z else
    let x := B.point f n z
    B.out x (f.value (B.window n) (B.extra x) z)

private theorem out_code :
    Computes (fun i : Queries B.extra => i.1.n) (appended word B.extra)
      (fun i => B.out i.1 i.2) := by
  have P := WordAlgorithmJoin.size (word_fits _ _) B.extra_code
  exact (poly_iff (appended_fit (word_fits _ _) P)).mp B.reader

theorem read_computes {α : Type} {t : α → ℕ} {u : α → Message}
    (F : Fits t u) {n : α → ℕ} {z : α → Message}
    (N : Computes t u (digits n)) (Z : Computes t u z) :
    Computes t u (fun a => B.read f (n a) (z a)) := by
  have S := WordAlgorithmJoin.size F N
  have L : Computes t u (digits fun a => B.window (n a)) :=
    N.seq (((limit_computes B.coefficient B.degree).restrict n).raise S)
  have M : Computes t u (digits fun a => B.slots (n a)) :=
    N.seq ((B.slots_code.restrict n).raise S)
  let d := fun a => B.clip (n a) (z a)
  have D : Computes t u (fun a => input (d a)) :=
    WordAlgorithmPair.mk F N (take F Z L)
  have A : Computes t u (fun a => B.first (n a) (z a)) :=
    D.seq ((((poly_iff (fits _ _)).mp B.classical).restrict d).raise S)
  let x := fun a => B.point f (n a) (z a)
  have I : Computes t u (fun a => input (x a)) :=
    WordAlgorithmPair.mk F N (f.prefix_computes F L M Z)
  have W : Computes t u (fun a => word (x a)) :=
    I.seq (((padded B.coefficient B.degree).restrict x).raise S)
  have E : Computes t u (digits fun a => B.extra (x a)) :=
    W.seq ((B.extra_code.restrict x).raise S)
  have V := f.value_computes F L E Z
  let j (a : α) : Queries B.extra :=
    ⟨x a, f.value (B.window (n a)) (B.extra (x a)) (z a)⟩
  have R := (cat F W V).seq ((B.out_code.restrict j).raise S)
  exact byBit F (f.test_computes F Z) A R

private theorem test_take {K : ℕ} (a : 2 ≤ K) (z : Message) :
    f.test (z.take K) = f.test z := by
  cases f <;> simp only [Mode.test, List.take_take, min_eq_left a,
    min_eq_left (show 1 ≤ K by omega)]

private theorem test_append (w z : Message) (a : 2 ≤ w.length) :
    f.test (w ++ z) = f.test w := by
  cases f <;> simp only [Mode.test, List.take_append_of_le_length a,
    List.take_append_of_le_length (show 1 ≤ w.length by omega)]

private theorem window_two (n : ℕ) : 2 ≤ B.window n :=
  Nat.le_add_left ..

theorem read_first (n : ℕ) (w : Message) {K : ℕ} (L : B.window n ≤ K)
    (T : f.test w = true) : B.read f n (w.take K) = B.first n w := by
  rw [read, test_take f ((B.window_two n).trans L), T, ite_eq_left rfl]
  simp only [first, clip, List.take_take, min_eq_left L]

private theorem prefix_take (L m : ℕ) {K : ℕ} (a : L + f.bytes m ≤ K) (z : Message) :
    f.prefix L m (z.take K) = f.prefix L m z := by
  unfold Mode.prefix
  rw [List.length_take, List.take_take]
  congr 1
  omega

private theorem value_take (L m : ℕ) {K : ℕ} (a : L + f.bytes m ≤ K) (z : Message) :
    f.value L m (z.take K) = f.value L m z := by
  by_cases h : z.length ≤ K
  · rw [List.take_of_length_le h]
  have e : (f.prefix L m z).length = L := by
    rw [Mode.prefix, List.length_take]
    omega
  simp only [Mode.value, prefix_take f L m a, e, lt_self_iff_false, ite_false]

private theorem point_code (n : ℕ) (w : Message) {K : ℕ}
    (L : B.window n + f.bytes (B.slots n) ≤ K) (h : Bits (B.extra (B.clip n w))) :
    B.point f n ((w ++ f.code h).take K) = B.clip n w := by
  have e : B.slots n = B.extra (B.clip n w) := B.slots_eq (B.clip n w)
  have p : f.prefix (B.window n) (B.slots n) ((w ++ f.code h).take K) =
      w.take (B.window n) := by
    rw [prefix_take f _ _ L, e, f.prefix_code]
  have ext {s t : Message} (a : s.length ≤ B.window n) (b : t.length ≤ B.window n)
      (eq : s = t) : (⟨n,s,a⟩ : B.Domain) = ⟨n,t,b⟩ := by subst t; rfl
  exact ext (f.prefix_bound _ _ _) (List.length_take_le ..) p

theorem read_code (n : ℕ) (w : Message) {K : ℕ}
    (L : B.window n + f.bytes (B.slots n) ≤ K) (T : f.test w = false)
    (W : 2 ≤ w.length) (h : Bits (B.extra (B.clip n w))) :
    B.read f n ((w ++ f.code h).take K) = B.answer (B.clip n w) h := by
  have a : 2 ≤ K := (B.window_two n).trans ((Nat.le_add_right ..).trans L)
  have b : B.window n + f.bytes (B.extra (B.clip n w)) ≤ K := by
    rw [← B.slots_eq (B.clip n w)]
    exact L
  simp only [read, test_take f a, test_append f w _ W, T, Bool.false_eq_true, ite_false]
  rw [B.point_code f n w L h, value_take f _ _ b, f.value_code]
  rfl

end
end OwfCommit.PrintedCircuit.Static.Window.Box
