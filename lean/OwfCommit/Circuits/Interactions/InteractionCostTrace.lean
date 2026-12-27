import OwfCommit.Model.PrefixExecution

/-!
# Recording actual controller calls without changing an interactive law

The log is proof instrumentation. It is never passed to a continuation.
Each operation produces the original distribution on its first component
and a worst-case bound on every supported list of calls. Failure branches
stop adding requests, even if the public scheduler keeps running.
-/

namespace OwfCommit.CircuitInteractionCost

open PrefixExecution

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 380000

/-- A preparation, an adaptive operation with its observation, or a
standalone reader. The words are semantic inputs. Cost will be charged for
the fixed hardware input ports irrespective of the full word length. -/
inductive Request where
  | boot
  | invoke (dim : ℕ) (packet : List Bool)
  | observe (packet : List Bool)

structure Trace {X : Type} (μ : PMF X) (limit : ℕ) where
  law : PMF (X × List Request)
  erase : law.map Prod.fst = μ
  count : ∀ z ∈ law.support, z.2.length ≤ limit

namespace Trace

variable {X Y : Type} {μ : PMF X} {ν : X → PMF Y} {a b : ℕ}

def relax (A : Trace μ a) (le : a ≤ b) : Trace μ b :=
  ⟨A.law,A.erase,fun z hz => (A.count z hz).trans le⟩

def record (μ : PMF X) (xs : List Request) (h : xs.length ≤ a) : Trace μ a where
  law := μ.map (fun x => (x,xs))
  erase := by rw [PMF.map_comp]; exact PMF.map_id _
  count := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact h

def skip (μ : PMF X) (a : ℕ) : Trace μ a := record μ [] (Nat.zero_le _)

def once (μ : PMF X) (r : Request) : Trace μ 1 := record μ [r] le_rfl

def map (A : Trace μ a) (f : X → Y) : Trace (μ.map f) a where
  law := A.law.map (fun z => (f z.1,z.2))
  erase := by
    conv_rhs => rw [← A.erase]
    rw [PMF.map_comp,PMF.map_comp]
    rfl
  count := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact A.count x hx

/-- Every branch runs its own continuation. The support restriction is
used only for the inequality, so no membership test is needed to run it. -/
def supported {size : X → ℕ} (A : Trace μ a) (B : ∀ x, Trace (ν x) (size x))
    (fit : ∀ x ∈ μ.support, size x ≤ b) : Trace (μ.bind ν) (a+b) where
  law := A.law.bind fun x => (B x.1).law.map fun y => (y.1,x.2 ++ y.2)
  erase := by
    rw [PMF.map_bind]
    conv_rhs => rw [← A.erase,PMF.bind_map]
    congr 1
    funext x
    rw [PMF.map_comp]
    exact (B x.1).erase
  count := by
    intro z hz
    obtain ⟨x,hx,h⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    have mem : x.1 ∈ μ.support := by
      rw [← A.erase]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨x,hx,rfl⟩
    exact List.length_append.trans_le
      (Nat.add_le_add (A.count x hx) (((B x.1).count y hy).trans (fit x.1 mem)))

def bind (A : Trace μ a) (B : ∀ x, Trace (ν x) b) : Trace (μ.bind ν) (a+b) :=
  A.supported (size := fun _ => b) B (fun _ _ => le_rfl)

def finish (A : Trace μ a) (f : X → List Request) (fit : ∀ x, (f x).length ≤ b) :
    Trace μ (a+b) where
  law := A.law.map fun x => (x.1,x.2 ++ f x.1)
  erase := by rw [PMF.map_comp]; exact A.erase
  count := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact List.length_append.trans_le (Nat.add_le_add (A.count x hx) (fit x.1))

section Process

variable (F : Process X) (start : Trace F.initial a)
    (move : ∀ j s, Trace (F.step j s) b)

def advance (j : ℕ) : ∀ o, Trace (F.advance j o) b
  | none => skip _ _
  | some s => move j s

/-- Execute exactly the scheduled prefix. An absorbed failure has an
empty continuation. -/
def run : ∀ k, Trace (F.run k) (a + k*b)
  | 0 => (start.map some).relax (by simp)
  | k+1 => ((run k).bind (advance F move k)).relax (by rw [Nat.succ_mul,Nat.add_assoc])

end Process
end Trace

end
end OwfCommit.CircuitInteractionCost
