import OwfCommit.Machines.StackPrograms.Code

/-! Assign physical stack numbers and jump targets to a finite
fragment. The extra label is its halt instruction. -/
namespace OwfCommit.StackProgramLower

open UniformWordMachine StackProgramCode
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {S : Type} [DecidableEq S] (B : Block S) {s l : ℕ}
  (r : S ≃ Fin (s+1)) (p : Option B.PC ≃ Fin (l+1))

theorem numbering {X : Type} [Finite X] (a : X) : ∃ k : ℕ, ∃ e : X ≃ Fin (k+1), e a = 0 := by
  classical
  let _ := Fintype.ofFinite X
  let _ : Nonempty X := ⟨a⟩
  let k := Fintype.card X - 1
  have eq : Fintype.card X = k+1 := (Nat.sub_add_cancel Fintype.card_pos).symm
  let e := Fintype.equivFinOfCardEq eq
  exact ⟨k,e.trans (Equiv.swap (e a) 0),by simp⟩

def lower : Op S (Option B.PC) → Instruction (Fin (s+1)) (Fin (l+1))
  | .go j => .jump (p j)
  | .put i b j => .push (r i) b (p j)
  | .out b j => .emit b (p j)
  | .read i f => .pop (r i) (p (f none)) (p (f (some false))) (p (f (some true)))

def command : Option B.PC → Instruction (Fin (s+1)) (Fin (l+1))
  | none => .halt
  | some i => lower B r p (B.table i)

def compiled : Program := ⟨s,l,Vector.ofFn fun j => command B r p (p.symm j)⟩

def cells (σ : Bank S) : Vector Word (s+1) := Vector.ofFn fun i => σ (r.symm i)
def state (j : Option B.PC) (σ : Bank S) : Config (compiled B r p) := ⟨p j,cells r σ⟩

omit [DecidableEq S] in
theorem command_at (j : Option B.PC) :
    (compiled B r p).table[(p j).val]'(p j).isLt = command B r p j := by
  simp [compiled]

omit [DecidableEq S] in
theorem cells_read (i : S) (σ : Bank S) :
    (cells r σ)[(r i).val]'(r i).isLt = σ i := by simp [cells]

theorem cells_set (i : S) (σ : Bank S) (w : Word) :
    (cells r σ).set (r i).val w (r i).isLt = cells r (Function.update σ i w) := by
  apply Vector.ext
  intro j hj
  simp only [Vector.getElem_set,cells,Vector.getElem_ofFn,Function.update_apply]
  have eq : (r i).val = j ↔ r.symm ⟨j,hj⟩ = i := by
    rw [← r.injective.eq_iff (a := r.symm ⟨j,hj⟩),Equiv.apply_symm_apply,Fin.ext_iff]
    exact eq_comm
  simp only [eq]

theorem step (i : B.PC) (σ : Bank S) :
    let ans := (B.table i).act σ
    (compiled B r p).step (state B r p (some i) σ) =
      .advance (state B r p ans.1 ans.2.1) ans.2.2.head? := by
  dsimp only
  unfold Program.step state
  simp only [command_at,command]
  cases h : B.table i with
  | go => rfl
  | out => rfl
  | put a b j =>
    simp only [lower,Op.act]
    erw [cells_read,cells_set]
    rfl
  | read a f =>
    simp only [lower,Op.act]
    erw [cells_read]
    cases x : σ a with
    | nil => rfl
    | cons b w =>
      dsimp only
      erw [cells_set]
      cases b <;> rfl

theorem head_word {X : Type} (op : Op S X) (σ : Bank S) (w : Word) (k : ℕ) :
    Result.prepend (op.act σ).2.2.head? ⟨w,k⟩ = ⟨(op.act σ).2.2 ++ w,k+1⟩ := by
  cases op with
  | read s f => simp only [Op.act]; cases σ s <;> rfl
  | _ => rfl

theorem realize {i : Option B.PC} {σ τ : Bank S} {w : Word} {k : ℕ} (h : Path B i σ τ w k) :
    (compiled B r p).eval (k+1) (state B r p i σ) = some ⟨w,k+1⟩ := by
  induction h with
  | done σ =>
    have stop : (compiled B r p).step (state B r p none σ) = .halt := by
      unfold Program.step state
      simp only [command_at,command]
    rw [Program.eval,stop]
  | @more i j σ τ υ bits out n head tail ih =>
    have hop := step B r p i σ
    have piece := head_word (B.table i) σ out (n+1)
    rw [head] at hop piece
    dsimp only at hop piece
    rw [Program.eval,hop]
    simp only [ih,Option.map_some,piece]

def init (src : S) (u : Word) : Bank S := fun i => if i = src then u else []

theorem start_state (src : S) (u : Word) (a : r src = 0) (b : p (some B.entry) = 0) :
    (compiled B r p).start u = state B r p (some B.entry) (init src u) := by
  have h : ((compiled B r p).start u).cells = cells r (init src u) := by
    apply Vector.ext
    intro j hj
    simp only [compiled,Program.start,cells,Vector.getElem_ofFn,init,Equiv.symm_apply_eq,a]
  unfold state
  rw [b,← h]
  rfl

theorem compile [Finite S] (src : S) : ∃ P : Program,
    ∀ {u w : Word} {σ : Bank S} {t : ℕ}, Runs B (init src u) σ w t →
      ∃ a, P.run (t+1) u = some a ∧ a.output = w := by
  obtain ⟨s,r,a⟩ := numbering src
  obtain ⟨l,p,b⟩ := numbering (some B.entry)
  refine ⟨compiled B r p,?_⟩
  rintro u w σ t ⟨k,le,path⟩
  refine ⟨⟨w,k+1⟩,?_,rfl⟩
  rw [Program.run,start_state B r p src u a b]
  exact Program.eval_more_fuel _ _ _ _ (realize B r p path) (Nat.succ_le_succ le)

end

end OwfCommit.StackProgramLower
