import OwfCommit.Machines.UniformWordMachine

/-! Finite fragments of the stack transducer. Local labels and a
single exit allow the jump targets to be wired together at compile time.
The trace records the exact bits emitted and a bound on all steps. -/
namespace OwfCommit.StackProgramCode

open UniformWordMachine
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

abbrev Word := List Bool
abbrev Bank (S : Type) := S → Word

inductive Op (S L : Type) where
  | go (next : L)
  | put (s : S) (b : Bool) (next : L)
  | read (s : S) (next : Option Bool → L)
  | out (b : Bool) (next : L)

variable {S L K : Type} [DecidableEq S]

def Op.map (f : L → K) : Op S L → Op S K
  | .go i => .go (f i)
  | .put s b i => .put s b (f i)
  | .read s next => .read s (f ∘ next)
  | .out b i => .out b (f i)

def Op.act (σ : Bank S) : Op S L → L × Bank S × Word
  | .go i => (i,σ,[])
  | .put s b i => (i,Function.update σ s (b::σ s),[])
  | .read s next =>
    match σ s with
    | [] => (next none,σ,[])
    | b::bs => (next (some b),Function.update σ s bs,[])
  | .out b i => (i,σ,[b])

theorem Op.mapped (σ : Bank S) (f : L → K) (op : Op S L) :
    (op.map f).act σ = Prod.map f id (op.act σ) := by
  cases op with
  | read s next => simp only [map,act]; cases σ s <;> rfl
  | _ => rfl

structure Block (S : Type) where
  PC : Type
  finite : Finite PC
  entry : PC
  table : PC → Op S (Option PC)

instance (B : Block S) : Finite B.PC := B.finite

inductive Path (B : Block S) : Option B.PC → Bank S → Bank S → Word → ℕ → Prop where
  | done (σ) : Path B none σ σ [] 0
  | more {i j σ τ υ bits out k}
      (head : (B.table i).act σ = (j,τ,bits))
      (tail : Path B j τ υ out k) : Path B (some i) σ υ (bits ++ out) (k+1)

def Runs (B : Block S) (σ τ : Bank S) (out : Word) (t : ℕ) : Prop :=
  ∃ k, k ≤ t ∧ Path B (some B.entry) σ τ out k

variable {B D : Block S} {σ τ υ : Bank S} {w z : Word} {k t : ℕ}

theorem Runs.weaken (h : Runs B σ τ w k) (le : k ≤ t) : Runs B σ τ w t := by
  obtain ⟨j,hj,p⟩ := h
  exact ⟨j,hj.trans le,p⟩

theorem Path.link {i : Option B.PC} (h : Path B i σ τ w k)
    (f : B.PC → D.PC) {leave : Option D.PC}
    (copy : ∀ j, D.table (f j) = (B.table j).map (fun p => p.elim leave (some ∘ f)))
    (next : Path D leave τ υ z t) :
    Path D (i.elim leave (some ∘ f)) σ υ (w++z) (k+t) := by
  induction h with
  | done => simpa using next
  | @more i j a b c bits out n head tail ih =>
    rw [List.append_assoc,Nat.succ_add]
    apply Path.more (i := f i) _ (ih next)
    rw [copy,Op.mapped,head]
    rfl

def unit (op : Op S (Option Unit)) : Block S :=
  ⟨Unit,inferInstance,(),fun _ => op⟩

def idle (S : Type) : Block S := unit (.go none)
def put (s : S) (b : Bool) : Block S := unit (.put s b none)
def out (S : Type) (b : Bool) : Block S := unit (.out b none)

theorem idle_run (σ : Bank S) : Runs (idle S) σ σ [] 1 :=
  ⟨1,le_rfl,Path.more (bits := []) rfl (.done _)⟩

theorem put_run (σ : Bank S) (s : S) (b : Bool) :
    Runs (put s b) σ (Function.update σ s (b::σ s)) [] 1 :=
  ⟨1,le_rfl,Path.more (bits := []) rfl (.done _)⟩

theorem out_run (σ : Bank S) (b : Bool) : Runs (out S b) σ σ [b] 1 :=
  ⟨1,le_rfl,Path.more (bits := [b]) rfl (.done _)⟩

def seq (A B : Block S) : Block S where
  PC := A.PC ⊕ B.PC
  finite := inferInstance
  entry := .inl A.entry
  table
    | .inl i => (A.table i).map (fun p => p.elim (some (.inr B.entry)) (some ∘ Sum.inl))
    | .inr j => (B.table j).map (fun p => p.elim none (some ∘ Sum.inr))

theorem Runs.thenDo (h : Runs B σ τ w k) (g : Runs D τ υ z t) :
    Runs (seq B D) σ υ (w++z) (k+t) := by
  obtain ⟨i,hi,p⟩ := h
  obtain ⟨j,hj,q⟩ := g
  have right : Path (seq B D) (some (Sum.inr D.entry)) τ υ z j := by
    simpa using q.link (D := seq B D) Sum.inr (leave := none) (fun _ => rfl) (.done υ)
  exact ⟨i+j,Nat.add_le_add hi hj,p.link (D := seq B D) Sum.inl (fun _ => rfl) right⟩

end OwfCommit.StackProgramCode
