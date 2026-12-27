import OwfCommit.Machines.StackPrograms.Code

/-! Branch and loop macros. The loop tests the named stack once at
the start of each pass. Reading a zero can alternatively end the loop. -/
namespace OwfCommit.StackProgramBranches

open UniformWordMachine StackProgramCode
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {S : Type} [DecidableEq S]

def branch (s : S) (f : Option Bool → Block S) : Block S where
  PC := Option (Σ b, (f b).PC)
  finite := inferInstance
  entry := none
  table
    | none => .read s (fun b => some (some ⟨b,(f b).entry⟩))
    | some ⟨b,i⟩ => ((f b).table i).map
        (fun p => p.elim none (some ∘ (fun i => some ⟨b,i⟩)))

def test (s : S) (empty zero one : Block S) : Block S :=
  branch s (fun b => b.elim empty (fun v => if v then one else zero))

def repeatOn (s : S) (zeros : Bool) (f : Bool → Block S) : Block S where
  PC := Option (Σ b, (f b).PC)
  finite := inferInstance
  entry := none
  table
    | none => .read s (fun b => b.elim none (fun v =>
        if v || zeros then some (some ⟨v,(f v).entry⟩) else none))
    | some ⟨b,i⟩ => ((f b).table i).map
        (fun p => p.elim (some none) (some ∘ (fun i => some ⟨b,i⟩)))

def unaryLoop (s : S) (B : Block S) := repeatOn s false (fun _ => B)
def drain (s : S) (f : Bool → Block S) := repeatOn s true f

variable {s : S} {σ τ υ : Bank S} {a z w : Word} {k t : ℕ}

theorem branch_empty {f : Option Bool → Block S} (empty : σ s = [])
    (h : Runs (f none) σ τ w k) : Runs (branch s f) σ τ w (k+1) := by
  obtain ⟨i,hi,p⟩ := h
  refine ⟨i+1,Nat.succ_le_succ hi,?_⟩
  have tail := p.link (D := branch s f) (fun j => some ⟨none,j⟩) (leave := none)
    (fun _ => rfl) (.done τ)
  rw [List.append_nil,Nat.add_zero] at tail
  refine Path.more (bits := []) ?_ tail
  simp [branch,Op.act,empty]

theorem branch_pop {f : Option Bool → Block S} {b : Bool} (head : σ s = b::a)
    (h : Runs (f (some b)) (Function.update σ s a) τ w k) :
    Runs (branch s f) σ τ w (k+1) := by
  obtain ⟨i,hi,p⟩ := h
  refine ⟨i+1,Nat.succ_le_succ hi,?_⟩
  have tail := p.link (D := branch s f) (fun j => some ⟨some b,j⟩) (leave := none)
    (fun _ => rfl) (.done τ)
  rw [List.append_nil,Nat.add_zero] at tail
  refine Path.more (bits := []) ?_ tail
  simp [branch,Op.act,head]

theorem repeat_empty {f : Bool → Block S} {zeros : Bool} (empty : σ s = []) :
    Runs (repeatOn s zeros f) σ σ [] 1 := by
  refine ⟨1,le_rfl,Path.more (bits := []) ?_ (.done σ)⟩
  simp [repeatOn,Op.act,empty]

theorem repeat_zero {f : Bool → Block S} (head : σ s = false::a) :
    Runs (repeatOn s false f) σ (Function.update σ s a) [] 1 := by
  refine ⟨1,le_rfl,Path.more (bits := []) ?_ (.done _)⟩
  simp [repeatOn,Op.act,head]

theorem repeat_more {f : Bool → Block S} {b zeros : Bool} (head : σ s = b::a)
    (go : (b || zeros) = true)
    (h : Runs (f b) (Function.update σ s a) τ w k)
    (g : Runs (repeatOn s zeros f) τ υ z t) :
    Runs (repeatOn s zeros f) σ υ (w++z) (k+t+1) := by
  obtain ⟨i,hi,p⟩ := h
  obtain ⟨j,hj,q⟩ := g
  have tail := p.link (D := repeatOn s zeros f) (fun j => some ⟨b,j⟩)
    (fun _ => rfl) q
  refine ⟨i+j+1,Nat.succ_le_succ (Nat.add_le_add hi hj),Path.more (bits := []) ?_ tail⟩
  cases b <;> cases zeros <;> first | contradiction | simp [repeatOn,Op.act,head]

theorem unary_more {B : Block S} (head : σ s = true::a)
    (h : Runs B (Function.update σ s a) τ w k)
    (g : Runs (unaryLoop s B) τ υ z t) :
    Runs (unaryLoop s B) σ υ (w++z) (k+t+1) :=
  repeat_more (f := fun _ => B) head rfl h g

theorem drain_more {f : Bool → Block S} {b : Bool} (head : σ s = b::a)
    (h : Runs (f b) (Function.update σ s a) τ w k) (g : Runs (drain s f) τ υ z t) :
    Runs (drain s f) σ υ (w++z) (k+t+1) :=
  repeat_more (f := f) head (by simp) h g

end OwfCommit.StackProgramBranches
