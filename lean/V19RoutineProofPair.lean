import V19RoutineProofJoin

/-! A unary field followed by an arbitrary tail with bounded projections. -/
namespace OwfCommit.V19RoutineProofPair

open V19UniformWordMachine V19StackProofCode V19StackProofBranches V19StackProofUnary
local infixr:62 " ▷ₛ " => V19StackProofCode.seq
open V19StackProofLower
open V19StackProofRoute
open V19RoutineProofFinite V19RoutineProofGrowth
open V19RoutineProofCalc V19RoutineProofMove V19StackProofCompose
open V19RoutineProofSave V19RoutineProofFlush V19StackProofEmbed
open V19RoutineProofInvoke
open V19RoutineProofJoin
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def pack (n : ℕ) (t : Word) := ones n ++ false :: t

@[simp] theorem pack_len (n : ℕ) (t : Word) : (pack n t).length = n + (t.length+1) := by
  simp [pack,ones]

def first (s k : ℕ) := move s k ▷ₛ remove s ▷ₛ move k s
def rest (s k : ℕ) := move s k ▷ₛ clear k

variable {σ : Mem} {s k n : ℕ} {t : Word}

theorem split_run (ne : s ≠ k) (src : σ s = pack n t) (free : σ k = []) :
    Runs (move s k) σ (wr (wr σ s t) k (ones n)) [] (2*n+1) := by
  have run := decode (n := n) (tail := t) ne src
  rwa [free,List.append_nil] at run

theorem first_run (ne : s ≠ k) (src : σ s = pack n t) (free : σ k = []) :
    Runs (first s k) σ (wr σ s (ones n)) [] (4*n+2*t.length+3) := by
  have A := split_run ne src free
  have B := remove_run (σ := wr (wr σ s t) k (ones n)) (s := s) (u := t) (by simp [ne])
  rw [wr_comm _ (Ne.symm ne),wr_twice] at B
  have C := move_all (σ := wr (wr σ s []) k (ones n)) (n := n) (Ne.symm ne) (wr_self ..)
  rw [wr_other _ _ ne,wr_self,List.append_nil,wr_twice,wr_comm _ ne [] [],
    same_empty free,wr_twice] at C
  exact (A.thenDo (B.thenDo C)).weaken (by omega)

theorem rest_run (ne : s ≠ k) (src : σ s = pack n t) (free : σ k = []) :
    Runs (rest s k) σ (wr σ s t) [] (4*n+2) := by
  have B := V19StackProofUnary.erase (σ := wr (wr σ s t) k (ones n)) (s := k) (n := n)
    (wr_self ..)
  rw [wr_twice,wr_comm _ ne t [],same_empty free] at B
  exact ((split_run ne src free).thenDo B).weaken (by omega)

variable {X : Type} {r a : X → ℕ} {u v : X → Word}

def pair (a : X → ℕ) (v : X → Word) : X → Word := fun x => pack (a x) (v x)

theorem bounded (p : Poly r a) (q : Fits r v) : Fits r (pair a v) := by
  simp only [Fits,pair,pack_len]
  exact p.add (Poly.add q (const r 1))

theorem mk (input : Fits r u) (A : Computes r u (digits a)) (B : Computes r u v) :
    Computes r u (pair a v) :=
  V19RoutineProofRelease.append A (B.seq (V19RoutineProofRelease.putConst r _ [false]))
    input (fits_of_computes A input)

theorem head (p : Fits r (pair a v)) : Computes r (pair a v) (digits a) := by
  have len : Poly r (fun x => a x + ((v x).length+1)) := by simpa [Fits,pair] using p
  have l : Poly r a := len.mono (by intro x; omega)
  have t : Poly r (fun x => (v x).length) := len.mono (by intro x; omega)
  have cost := (((const r 4).mul l).add ((const r 2).mul t)).add (const r 3)
  exact ⟨_,cost,fun s k lt => ⟨first s k,fun _ _ src h => first_run (ne_of_lt lt) src (h k le_rfl)⟩⟩

theorem tail (p : Fits r (pair a v)) : Computes r (pair a v) v := by
  have len : Poly r (fun x => a x + ((v x).length+1)) := by simpa [Fits,pair] using p
  have l : Poly r a := len.mono (by intro x; omega)
  have cost := ((const r 4).mul l).add (const r 2)
  exact ⟨_,cost,fun s k lt => ⟨rest s k,fun _ _ src h => rest_run (ne_of_lt lt) src (h k le_rfl)⟩⟩

end OwfCommit.V19RoutineProofPair
