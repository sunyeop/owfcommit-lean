import OwfCommit.Circuits.Printing.Character
import OwfCommit.Circuits.Adaptive.SenderFamily

/-!
# A fixed input length for all requests at one security parameter

The input is unary n, a delimiter, the unary length of w, another
delimiter, w itself and enough ones to obtain a constant size. Both
directions of this classical encoding use only the actual input bits.
-/
namespace OwfCommit.PrintedCircuit.Static.Window

open AdaptiveSender (Input input fits limit limit_computes)
open WordAlgorithmCalc (Fits Computes identity)
open WordAlgorithmGrowth (Poly self)
open WordAlgorithmPair (pair pack pack_len head tail)
open WordAlgorithmJoin (digits number plus)
open WordAlgorithmFlush (fits_of_computes)
open GateArithmeticPacket (cat)
open StackProgramUnary (ones)
open CircuitDefer (Queries)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 3100

variable {c k : ℕ}

def capacity (c k n : ℕ) := n + (limit c k n + limit c k n) + 2

def filler (x : Input c k) := limit c k x.n - x.w.length

def body (x : Input c k) :=
  pack x.w.length (x.w ++ ones (filler x + filler x))

def word (x : Input c k) := pack x.n (body x)

theorem length (x : Input c k) : (word x).length = capacity c k x.n := by
  have f := x.bound
  simp only [word,body,pack_len,List.length_append,ones,List.length_replicate,filler,capacity]
  omega

theorem size (c k : ℕ) : Computes id (digits id) (digits (capacity c k)) := by
  have F := WordAlgorithmJoin.fit.mpr (self (id : ℕ → ℕ))
  have L := limit_computes c k
  exact plus F (plus F (identity _ _) (plus F L L)) (number F 2)

theorem capacity_poly (c k : ℕ) : Poly id (capacity c k) :=
  WordAlgorithmJoin.size (WordAlgorithmJoin.fit.mpr (self id)) (size c k)

theorem word_fits (c k : ℕ) : Fits (Input.n (c := c) (k := k)) word :=
  ((capacity_poly c k).restrict Input.n).mono (fun x => (length x).le)

theorem word_n (c k : ℕ) : Computes (Input.n (c := c) (k := k)) word (digits Input.n) :=
  head (a := Input.n) (v := body) (word_fits c k)

theorem word_w (c k : ℕ) : Computes (Input.n (c := c) (k := k)) word Input.w := by
  have F := word_fits c k
  have B : Computes Input.n word (body (c := c) (k := k)) :=
    tail (a := Input.n) (v := body) F
  have G := fits_of_computes B F
  let f (x : Input c k) := x.w ++ ones (filler x + filler x)
  have L := B.seq (head (a := fun x => x.w.length) (v := f) G)
  have T := B.seq (tail (a := fun x => x.w.length) (v := f) G)
  apply (WordAlgorithmSlice.take F T L).output
  intro x
  exact List.take_left ..

theorem padded (c k : ℕ) :
    Computes (Input.n (c := c) (k := k)) input word := by
  have F := fits c k
  have N := head (a := Input.n) (v := Input.w) F
  have U := tail (a := Input.n) (v := Input.w) F
  have L := U.seq (WordAlgorithmLength.length (fits_of_computes U F))
  have T := N.seq ((limit_computes c k).restrict (Input.n (c := c) (k := k)))
  have P := WordAlgorithmSub.minus F T L
  exact WordAlgorithmPair.mk F N
    (WordAlgorithmPair.mk F L (cat F U (plus F P P)))

theorem unpadded (c k : ℕ) : Computes (Input.n (c := c) (k := k)) word input :=
  WordAlgorithmPair.mk (word_fits _ _) (word_n _ _) (word_w _ _)

theorem frame_ok (c k : ℕ) : Framed (Input.n (c := c) (k := k)) word := by
  refine ⟨word_fits c k,(self _).mono (fun x => by rw [length]; unfold capacity; omega),?_⟩
  intro a T
  let j (i : Queries a) := i.1.n
  have B := appended_fit (word_fits c k) T
  have e : Computes j (appended word a) (pair j (appended body a)) := by
    apply (identity _ _).output
    intro i
    simp only [j,appended,word,pair,pack,List.append_assoc,List.cons_append]
  have N := e.seq (head (fits_of_computes e B))
  have L := N.seq ((size c k).restrict j)
  apply from_length B _ (fun i => List.ofFn i.2) (fun _ => rfl)
  exact L.output fun i => by simp only [digits,length,j]

end OwfCommit.PrintedCircuit.Static.Window
