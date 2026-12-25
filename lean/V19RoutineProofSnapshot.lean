import V19RoutineProofArray

/-! Serialize a bounded machine configuration. One physical tick is a finite choice of word and cell operations. -/
namespace OwfCommit.V19RoutineProofSnapshot

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FairTapeMachine (WidthCode WidthProgram)
open V19CircuitProofTable (room lift index source extended)
open V19RoutineProofVector (eqWord finite_select)
open V19UniformWordMachine V19ReversibleTransducerSemantics
open V19CircuitProofPacket (cat)
open V19RoutineProofArray (array)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

abbrev Loc (P : Program) := Fin (P.extraLabels+1)
abbrev Bank (P : Program) := Fin (P.extraStacks+1)

variable {P : Program}

def tag (P : Program) (q : Option (Loc P)) := ((finSuccEquiv (P.extraLabels+1)).symm q).val

theorem tag_inj (P : Program) : Function.Injective (tag P) :=
  fun _ _ h => (finSuccEquiv (P.extraLabels+1)).symm.injective (Fin.ext h)

def state (P : Program) (q : Option (Loc P)) (t : ℕ) (rev : Word) (v : Word) :=
  pack (tag P q) (pack t (joinWords rev v))

def cells (s : Snapshot P) (i : Bank P) := s.cells[i.val]'i.isLt

def contents (s : Snapshot P) := array _ (cells s)

def dump (s : Snapshot P) := state P s.label s.steps s.revOutput (contents s)

def changed (s : Snapshot P) (i : Bank P) (v : Word) :=
  array _ (Function.update (cells s) i v)

def dispatch (s : Snapshot P) : Instruction (Bank P) (Loc P) → Word
  | .halt => state P none (s.steps+1) s.revOutput (contents s)
  | .jump j => state P (some j) (s.steps+1) s.revOutput (contents s)
  | .push i b j => state P (some j) (s.steps+1) s.revOutput (changed s i (b :: cells s i))
  | .emit b j => state P (some j) (s.steps+1) (b :: s.revOutput) (contents s)
  | .pop i e z o =>
    if cells s i = [] then state P (some e) (s.steps+1) s.revOutput (contents s)
    else
      let b := V19RoutineProofArray.first (cells s i)
      let next := changed s i (cells s i).tail
      if b then state P (some o) (s.steps+1) s.revOutput next
      else state P (some z) (s.steps+1) s.revOutput next

def execute (s : Snapshot P) : Option (Loc P) → Word
  | none => dump s
  | some j => dispatch s (P.table[j.val]'j.isLt)

theorem cell_set (s : Snapshot P) (i : Bank P) (v : Word) :
    (fun j : Bank P => (s.cells.set i.val v i.isLt)[j.val]'j.isLt) =
      Function.update (cells s) i v := by
  funext j
  simp only [Vector.getElem_set,Function.update_apply,Fin.ext_iff,cells]
  simp only [eq_comm (a := i.val)]

theorem exact_tick (s : Snapshot P) : execute s s.label = dump (Snapshot.tick P s) := by
  cases live : s.label with
  | none => rw [Snapshot.tick_halted live]; rfl
  | some j =>
    simp only [execute,Snapshot.tick,live,Program.step]
    cases op : P.table[j.val]'j.isLt with
    | halt | jump | emit => rfl
    | push i b j =>
      simp only [dispatch,changed,← cell_set]
      rfl
    | pop i e z o =>
      cases stack : s.cells[i.val]'i.isLt with
      | nil => simp only [dispatch,cells,stack,ite_true]; rfl
      | cons b w =>
        cases b <;> simp only [dispatch,changed,cells,stack,
          List.cons_ne_nil,ite_false,List.tail_cons,← cell_set] <;> rfl

variable {X : Type} {r : X → ℕ} {S : X → Snapshot P}

theorem bound (C : ∀ j, Fits r (fun x => cells (S x) j))
    (V : Fits r (fun x => (S x).revOutput)) (T : Poly r (fun x => (S x).steps)) :
    Fits r (fun x => dump (S x)) := by
  have a := V19RoutineProofArray.bounded (f := fun x => cells (S x)) C
  have small := (const r (P.extraLabels+2)).mono (g := fun x => tag P (S x).label)
    (fun x => ((finSuccEquiv (P.extraLabels+1)).symm (S x).label).isLt.le)
  exact V19RoutineProofPair.bounded small (V19RoutineProofPair.bounded T (joinBound V a))

theorem components (h : Fits r (fun x => dump (S x))) :
    let u := fun x => dump (S x)
    Computes r u (digits fun x => tag P (S x).label) ∧
    Computes r u (digits fun x => (S x).steps) ∧
    Computes r u (fun x => (S x).revOutput) ∧ Computes r u (fun x => contents (S x)) ∧
    ∀ j, Computes r u (fun x => cells (S x) j) := by
  unfold dump state at h
  have fst := V19RoutineProofPair.head h
  have rest := V19RoutineProofPair.tail h
  have a := fits_of_computes rest h
  have t := rest.seq (V19RoutineProofPair.head a)
  have both := rest.seq (V19RoutineProofPair.tail a)
  have b := fits_of_computes both h
  obtain ⟨v,all⟩ := V19RoutineProofSlice.split b
  have c := both.seq all
  exact ⟨fst,t,both.seq v,c,fun j => c.seq
    (V19RoutineProofArray.project (f := fun x => cells (S x)) (fits_of_computes c h) j)⟩

end OwfCommit.V19RoutineProofSnapshot
