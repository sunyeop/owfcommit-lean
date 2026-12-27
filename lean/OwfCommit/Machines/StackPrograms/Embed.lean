import OwfCommit.Machines.StackPrograms.Lower
import OwfCommit.Machines.StackPrograms.Unary

/-! Use a whole finite instruction table as a fragment. Halt takes one step and exits. -/
namespace OwfCommit.StackProgramEmbed

open UniformWordMachine StackProgramCode StackProgramBranches StackProgramUnary
local infixr:62 " ▷ₛ " => StackProgramCode.seq
open StackProgramLower
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable (P : Program)
abbrev Stack := Fin (P.extraStacks+1)
abbrev Label := Fin (P.extraLabels+1)

def unpack (cfg : Config P) : Bank (Stack P) := fun s => cfg.cells[s.val]'s.isLt

def instr : Instruction (Stack P) (Label P) → Op (Stack P) (Option (Label P))
  | .halt => .go none
  | .jump j => .go (some j)
  | .push s b j => .put s b (some j)
  | .emit b j => .out b (some j)
  | .pop s n z o => .read s (fun a => some (a.elim n (fun b => if b then o else z)))

def embed : Block (Stack P) where
  PC := Label P
  finite := inferInstance
  entry := 0
  table i := instr P (P.table[i.val]'i.isLt)

theorem set_stack (cfg : Config P) (i : Stack P) (j : Label P) (w : Word) :
    unpack P ⟨j,cfg.cells.set i.val w i.isLt⟩ = Function.update (unpack P cfg) i w := by
  funext s
  simp only [unpack,Vector.getElem_set,Function.update_apply,Fin.ext_iff]
  simp only [eq_comm (a := i.val)]

theorem step_spec (cfg : Config P) :
    ((embed P).table cfg.label).act (unpack P cfg) =
      match P.step cfg with
      | .halt => (none, unpack P cfg, [])
      | .advance next b => (some next.label,unpack P next,b.toList) := by
  simp only [embed,Program.step]
  cases a : P.table[cfg.label.val]'cfg.label.isLt with
  | push s b j => simp only [instr,Op.act,set_stack]; rfl
  | pop s n z o =>
    simp only [instr,Op.act]
    simp only [show unpack P cfg s = cfg.cells[s.val]'s.isLt from rfl]
    cases e : cfg.cells[s.val]'s.isLt with
    | nil => rfl
    | cons b w =>
      cases b <;> simp only [set_stack] <;> rfl
  | _ => rfl

theorem eval_path {k : ℕ} {cfg : Config P} {a : Result} (h : P.eval k cfg = some a) :
    ∃ τ, Path (embed P) (some cfg.label) (unpack P cfg) τ a.output a.steps := by
  induction k generalizing cfg a with
  | zero => simp [Program.eval] at h
  | succ k ih =>
    have step := step_spec P cfg
    rw [Program.eval] at h
    cases e : P.step cfg with
    | halt =>
      rw [e] at h step
      cases h
      exact ⟨_,Path.more (bits := []) step (.done _)⟩
    | advance next b =>
      rw [e] at h step
      obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨τ,r⟩ := ih hv
      exact ⟨τ,by cases b <;> exact Path.more step r⟩

theorem run_embed {k : ℕ} {u : Word} {a : Result} (h : P.run k u = some a) :
    ∃ τ, Runs (embed P) (init 0 u) τ a.output a.steps := by
  have eq : unpack P (P.start u) = init 0 u := by
    funext i
    simp [unpack,Program.start,init]
  obtain ⟨τ,r⟩ := eval_path P h
  rw [eq] at r
  exact ⟨τ,_,le_rfl,r⟩

end OwfCommit.StackProgramEmbed
