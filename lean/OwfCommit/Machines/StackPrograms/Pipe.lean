import OwfCommit.Machines.StackPrograms.Route

/-! Sequence two finite programs with a single reversal of the intermediate word. -/
namespace OwfCommit.StackProgramPipe

open UniformWordMachine StackProgramCode StackProgramBranches StackProgramUnary
local infixr:62 " ▷ₛ " => StackProgramCode.seq
open StackProgramLower
open StackProgramRoute
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

abbrev Rack (S T : Type) := S ⊕ Option T

variable {S T : Type} [DecidableEq S] [DecidableEq T]

def layout (σ : Bank S) (w : Word) (τ : Bank T) : Bank (Rack S T)
  | .inl s => σ s
  | .inr none => w
  | .inr (some t) => τ t

def target (t : T) : Rack S T := .inr (some t)
def buffer : Rack S T := .inr none

theorem routeLeft (τ : Bank T) : Routing (S := S) Sum.inl (some buffer)
    (fun σ w => layout σ w τ) := by
  constructor
  · intros; rfl
  · intro σ x i w
    funext j
    cases j with
    | inl a => by_cases e : a = i <;> simp [e,layout]
    | inr b => cases b <;> simp [layout]
  · intro σ x b
    funext i
    rcases i with _|(_|_) <;> simp [layout,buffer]

theorem routeRight (σ : Bank S) : Routing (S := T) target none
    (fun τ _ => layout σ [] τ) := by
  constructor
  · intros; rfl
  · intro τ x i w
    funext j
    rcases j with a|(_|b)
    · simp [layout,target]
    · simp [layout,target]
    · by_cases e : b = i <;> simp [e,layout,target]
  · intros; rfl

def transfer (t : T) : Block (Rack S T) := drain buffer (put (target t))

theorem transfer_run (σ : Bank S) (w y : Word) (t : T) :
    Runs (transfer t) (layout σ w (init t y)) (layout σ [] (init t (w.reverse ++ y)))
      [] (2*w.length+1) := by
  induction w generalizing y with
  | nil => exact repeat_empty rfl
  | cons b w ih =>
    let A := layout σ (b::w) (init t y)
    have pop : Function.update A buffer w = layout σ w (init t y) := by
      funext i
      rcases i with _|(_|_) <;> simp [buffer,A,layout]
    have put1 : Function.update (layout σ w (init t y)) (target t) (b::layout σ w (init t y) (target t)) =
        layout σ w (init t (b::y)) := by
      funext i
      rcases i with a|(_|j)
      · simp [layout,target]
      · simp [layout,target]
      · by_cases e : j = t <;> simp [e,layout,target,init]
    have a := put_run (layout σ w (init t y)) (target t) b
    rw [put1,← pop] at a
    rw [List.length_cons,List.reverse_cons,List.append_assoc,
      show 2*(w.length+1)+1 = 1+(2*w.length+1)+1 by omega]
    exact drain_more (b := b) (a := w) (f := put (target t)) rfl a (ih (b::y))

def pipe (A : Block S) (t : T) (B : Block T) : Block (Rack S T) :=
  route Sum.inl (some buffer) A ▷ₛ transfer t ▷ₛ route target none B

theorem pipe_run {A : Block S} {t : T} {B : Block T} {s : S} {u v w : Word}
    {σ : Bank S} {τ : Bank T} {k l : ℕ} (a : Runs A (init s u) σ v k)
    (b : Runs B (init t v) τ w l) :
    Runs (pipe A t B) (init (Sum.inl s) u) (layout σ [] τ) w (k+(2*v.length+1+l)) := by
  have first := routed_run (routeLeft (init t [])) a []
  have initEq : layout (init s u) [] (init t []) = init (Sum.inl s) u := by
    funext i
    rcases i with x|(_|y)
    · simp [layout,init]
    · simp [layout,init]
    · simp [layout,init]
  rw [initEq,List.append_nil] at first
  have move := transfer_run σ v.reverse [] t
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at move
  have last := routed_run (routeRight σ) b []
  exact first.thenDo (move.thenDo last)

end OwfCommit.StackProgramPipe
