import OwfCommit.Machines.WordAlgorithms.MapM

/-! Optional concatenation for dependent vectors of children, with exact failure propagation. -/
namespace OwfCommit.WordAlgorithmStream

open StackProgramCode
open WordAlgorithmGather (gather)
open GraphWire (encodeVector)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {α β : Type}

def combine (x y : Option Word) := x.bind fun a => y.map (a ++ ·)

def stream (f : α → Option Word) (l : List α) : Option Word :=
  (l.mapM f).map (fun t => t.flatMap id)

theorem single (f : α → Option Word) (a : α) : stream f [a] = f a := by
  rw [stream,List.mapM_cons,List.mapM_nil]
  cases f a <;> simp

theorem cons (f : α → Option Word) (a : α) (l : List α) :
    stream f (a::l) = combine (f a) (stream f l) := by
  rw [stream,List.mapM_cons,stream]
  cases f a <;> cases l.mapM f <;> rfl

theorem append (f : α → Option Word) (l v : List α) :
    stream f (l++v) = combine (stream f l) (stream f v) := by
  rw [stream,List.mapM_append,stream,stream]
  cases l.mapM f <;> cases v.mapM f <;> simp [combine]

theorem length {l : List (Option β)} {v : List β} (h : l.mapM id = some v) :
    v.length = l.length := by
  induction l generalizing v with
  | nil => cases h; rfl
  | cons a l ih =>
    rw [List.mapM_cons] at h
    cases a with
    | none => simp at h
    | some b =>
      cases e : l.mapM id with
      | none => simp [e] at h
      | some t =>
        rw [e] at h
        change some (b :: t) = some v at h
        obtain rfl := Option.some.inj h
        exact congrArg Nat.succ (ih e)

theorem gather_eq {k : ℕ} {v : Fin k → List α} {b : Fin k → Option β}
    (f : α → Option Word) (e : β → Word)
    (h : ∀ i, stream f (v i) = (b i).map e) :
    stream f (gather v) = ((List.ofFn b).mapM id).map (fun t => t.flatMap e) := by
  induction k with
  | zero => simp [gather,stream]
  | succ k ih =>
    have B := ih (v := fun i => v i.succ) (b := fun i => b i.succ) (fun i => h i.succ)
    unfold gather at B
    rw [gather,List.ofFn_succ,List.flatten_cons,append,h,B,List.ofFn_succ,List.mapM_cons]
    cases b 0 <;> cases (List.ofFn fun i : Fin k => b i.succ).mapM id <;> rfl

def build {k : ℕ} (p : (Fin k → β) → β) (b : Fin k → Option β) : Option β := do
  let children ← (List.ofFn b).mapM id
  if h : children.length = k then return p (fun i => children.get (Fin.cast h.symm i))
  else none

theorem cells {k : ℕ} (e : β → Word) (l : List β) (h : l.length = k) :
    encodeVector id (fun i : Fin k => e (l.get (Fin.cast h.symm i))) = l.flatMap e := by
  subst k
  rw [WordAlgorithmGather.vector]
  exact WordAlgorithmList.located _ _

theorem node {k : ℕ} {v : Fin k → List α} {b : Fin k → Option β}
    (f : α → Option Word) (e : β → Word) (p : (Fin k → β) → β) (hdr : Word)
    (h : ∀ i, stream f (v i) = (b i).map e)
    (eq : ∀ w, e (p w) = hdr ++ encodeVector id (fun i => e (w i))) :
    combine (some hdr) (stream f (gather v)) = (build p b).map e := by
  rw [gather_eq f e h,build]
  cases z : (List.ofFn b).mapM id with
  | none => rfl
  | some l =>
    have ok := (length z).trans List.length_ofFn
    simp only [combine,bind,Option.bind,dite_eq_left ok,pure,Option.map_some,eq]
    exact congrArg (fun t => some (hdr ++ t)) (cells e l ok).symm

end OwfCommit.WordAlgorithmStream
