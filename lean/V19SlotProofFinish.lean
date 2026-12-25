import V19SlotProofSpans
import V19SlotProofCompare

/-! A fixed-width coarse record and a single acceptance wire are
sufficient to implement every component of an active repair slot. -/
namespace OwfCommit.V19SlotProofFinish

open ClassicalInteraction V19FiniteGateSet V19GaugeProof V19MotionProof
open V19OpeningControlledGate (Word)
open V19OpeningNativeControl (enableWire dataWire)
open V19SlotProofReport (state)
open V19SlotProofCopy (readRun read_exact eraseRun)
open V19SlotProofCompare (check check_exact cost)
open V19SlotProofValid (live start size components)
open V19SlotProofLayout (slot Recorded wires)
open V19SlotProofGate (budget)
open V19SlotProofBuild (joint)
open V19SlotProofNested (Tag label both tape label_at)
open V19SlotProofSpans (front back apart live_front full_front full_back resetE resetJ)
open InstrumentDilation (workspace)
open scoped Classical

noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {p j k d m n : ℕ} {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Z]

def block (p k : ℕ) (r : Fin n ↪ Fin j) : Fin n ↪ Fin (p+j+2+(k+2)) where
  toFun i := front p j k (dataWire (r i))
  inj' := fun _ _ h => r.injective
    (Fin.ext (congrArg (fun i : Fin (j+2) => i.val) ((front p j k).injective h)))

def bit (p j : ℕ) (a : Fin k) : Fin 1 ↪ Fin (p+j+2+(k+2)) where
  toFun _ := back p j k (dataWire a)
  inj' := fun _ _ _ => Subsingleton.elim _ _

def watched (p k : ℕ) (r : Fin n ↪ Fin j) : Fin (n+1) ↪ Fin (p+j+2+(k+2)) where
  toFun := Fin.cons (back p j k (enableWire k)) (block p k r)
  inj' := by
    intro i z h
    cases i using Fin.cases <;> cases z using Fin.cases
    · rfl
    · exact ((apart _ _).symm h).elim
    · exact (apart _ _ h).elim
    · exact congrArg Fin.succ ((block p k r).injective h)

def pattern (v : Bits n) : Bits (n+1) := Fin.cons false v

theorem watched_eq (x : Bits (p+j+2+(k+2))) (r : Fin n ↪ Fin j) (v : Bits n) :
    x ∘ watched p k r = pattern v ↔ x (back p j k (enableWire k)) = false ∧ x ∘ block p k r = v := by
  constructor
  · intro h
    exact ⟨congrFun h 0,funext fun i => by
      simpa only [Function.comp_apply,watched,pattern,Function.Embedding.coeFn_mk,
        Fin.cons_succ] using congrFun h i.succ⟩
  · rintro ⟨a,b⟩
    funext i
    cases i using Fin.cases
    · exact a
    · rename_i i
      simpa only [Function.comp_apply,watched,pattern,Function.Embedding.coeFn_mk,
        Fin.cons_succ] using congrFun b i

def bitCode : Bool ↪ Bits 1 := ⟨fun b _ => b,fun _ _ e => congrFun e 0⟩

variable (J : Instrument X d) (E : Instrument Y d) (dim : 2^p = d)
    (t : Tag J j) (u : Tag E k)

theorem isBlank (y : Fin (workspace E)) :
    label E u y (enableWire k) = false ↔ y = InstrumentDilation.blank E := by
  obtain ⟨ry,rfl⟩ := (InstrumentDilation.index E).surjective y
  cases ry <;> simp [InstrumentDilation.blank,tape]

variable (read : Fin (localDim J) → Z) (accept : Y → Bool)
  (code : Z ↪ Bits n) (decode : Bits n → Z) (r : Fin n ↪ Fin j) (a : Fin k)

def CoarseBits : Prop :=
  ∀ i, label J t (finProdFinEquiv.symm i).2 ∘ (fun l => dataWire (r l)) = code (read i)

def AcceptBit : Prop :=
  ∀ y, label E u (finProdFinEquiv.symm y).2 (dataWire a) = accepted (joint J E) accept y

theorem coarseExact (time : n ≤ m) (inverse : ∀ z, decode (code z) = z)
    (h : CoarseBits J t read code r) :
    Reads (live J dim t k) read (readRun (block p k r) decode time) := by
  refine read_exact _ _ _ _ _ code inverse ?_
  intro i
  exact (congrArg (fun f : Bits (j+2) => f ∘ (fun l => dataWire (r l)))
    (live_front (k := k) J dim t i)).trans (h i)

theorem goodExact (time : 1 ≤ m) (h : AcceptBit J E u accept a) :
    Reads (both J E dim t u) (accepted (joint J E) accept)
      (readRun (bit p j a) (fun b : Bits 1 => b 0) time) := by
  refine read_exact _ _ _ _ _ bitCode (fun _ => rfl) ?_
  intro y
  obtain ⟨⟨x,z⟩,rfl⟩ := finProdFinEquiv.surjective y
  funext i
  have hy := h (finProdFinEquiv (x,z))
  rw [Equiv.symm_apply_apply] at hy
  exact (congrFun (full_back J E dim t u x z) (dataWire a)).trans hy

omit [Fintype Z] in
theorem observedExact (time : cost (n+1) ≤ m) (space : 2 ≤ m)
    (h : CoarseBits J t read code r) (z : Z) :
    Reads (both J E dim t u) (matchesBlank (joint J E) read z)
      (check (watched p k r) (pattern (code z)) time space) := by
  refine check_exact _ _ _ _ _ _ ?_
  intro i
  obtain ⟨⟨x,y⟩,rfl⟩ := finProdFinEquiv.surjective i
  have hv : state (both J E dim t u (finProdFinEquiv (x,y))) ∘ block p k r = code (read x) :=
    (congrArg (fun f : Bits (j+2) => f ∘ (fun l => dataWire (r l)))
      (full_front J E dim t u x y)).trans (h x)
  have flag : state (both J E dim t u (finProdFinEquiv (x,y))) (back p j k (enableWire k)) =
      label E u y (enableWire k) :=
    congrFun (full_back J E dim t u x y) (enableWire k)
  rw [watched_eq,flag,isBlank,hv,code.injective.eq_iff,matchesBlank,decide_eq_true_eq]
  change _ ↔ (finProdFinEquiv.symm (finProdFinEquiv (x,y))).2 = InstrumentDilation.blank E ∧
    read (finProdFinEquiv.symm (finProdFinEquiv (x,y))).1 = z
  rw [Equiv.symm_apply_apply]

variable (W : Word (p+j)) (A : Word (p+k))

theorem valid (recJ : Recorded J dim t W) (recE : Recorded E dim u A)
    (inverse : ∀ z, decode (code z) = z) (values : CoarseBits J t read code r)
    (verdict : AcceptBit J E u accept a)
    (timeJ : budget W (wires p j) ≤ m) (timeE : budget A (wires p k) ≤ m)
    (freeJ : 2*(j+2) ≤ m) (freeE : 2*(k+2) ≤ m) (time : cost (n+1) ≤ m) :
    ∃ C : Components Z (size p j k) m,
      Valid J (joint J E) read accept (start dim j k) (live J dim t k) (both J E dim t u) C := by
  have space : 2 ≤ m := by omega
  have within : n ≤ m := by unfold cost at time; omega
  have one : 1 ≤ m := by omega
  let R := readRun (block p k r) decode within
  let T := readRun (bit p j a) (fun b : Bits 1 => b 0) one
  let O := fun z => check (watched p k r) (pattern (code z)) time space
  let B := eraseRun (back p j k) freeE
  let F := eraseRun (front p j k) freeJ
  refine ⟨components W A timeJ timeE R T O B F,?_⟩
  exact V19SlotProofValid.valid J E dim t u W A timeJ timeE R T O B F read accept recJ recE
    (coarseExact J dim t read code decode r within inverse values)
    (goodExact J E dim t u accept a one verdict)
    (observedExact J E dim t u read code r time space values)
    (resetE J E dim t u freeE) (resetJ J dim t freeJ)

end
end OwfCommit.V19SlotProofFinish
