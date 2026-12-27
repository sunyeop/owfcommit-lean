import OwfCommit.Circuits.Frontier.Physical

/-!
# Exactly the fixed alphabet on arbitrary placed wires

The criterion here uses the upstream Circuit.IsOver predicate.
Any injection of the wires of an allowed gate is accepted. An arbitrary
circuit satisfying the criterion is represented with the same width,
the same order and the same number of instructions.
-/
namespace OwfCommit.FrontierCircuit

open Cslib.Quantum (GateCode Gate PlacedGate Circuit)
open FiniteGateSet (Local stepOf)
open UniformInverter (PhysicalStep)
open VerifierInputWalk (Steps)
open CircuitGates (project)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000

variable {q : ℕ}

def twoWire (a t : Fin q) (h : a ≠ t) : Fin 2 ↪ Fin q :=
  ⟨![a,t],by
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | simp [h,h.symm] at e⟩

def threeWire (a b t : Fin q) (u : a ≠ b) (v : a ≠ t) (w : b ≠ t) : Fin 3 ↪ Fin q :=
  ⟨![a,b,t],by
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | simp [u,v,w,u.symm,v.symm,w.symm] at e⟩

theorem basic_h (i : Fin q) :
    basic (.h i) = ⟨1,Gate.hadamard,oneWire i⟩ := by
  apply Option.some.inj
  rw [basic,← placed]
  simp [GateCode.toPlacedGate?,i.isLt,oneWire]

theorem basic_x (i : Fin q) :
    basic (.x i) = ⟨1,Gate.not,oneWire i⟩ := by
  apply Option.some.inj
  rw [basic,← placed]
  simp [GateCode.toPlacedGate?,i.isLt,oneWire]

theorem basic_cnot (a t : Fin q) (e : a ≠ t) :
    basic (.cnot a t e) = ⟨2,Gate.cnot,twoWire a t e⟩ := by
  apply Option.some.inj
  have ne : a.val ≠ t.val := fun h => e (Fin.ext h)
  rw [basic,← placed,GateCode.toPlacedGate?,dite_eq_left (And.intro a.isLt ⟨t.isLt,ne⟩)]
  rfl

theorem basic_toffoli (a b t : Fin q) (u : a ≠ b) (v : a ≠ t) (w : b ≠ t) :
    basic (.toffoli a b t u v w) = ⟨3,Gate.toffoli,threeWire a b t u v w⟩ := by
  apply Option.some.inj
  have ok : a.val < q ∧ b.val < q ∧ t.val < q ∧
      a.val ≠ b.val ∧ a.val ≠ t.val ∧ b.val ≠ t.val :=
    ⟨a.isLt,b.isLt,t.isLt,fun h => u (Fin.ext h),fun h => v (Fin.ext h),fun h => w (Fin.ext h)⟩
  rw [basic,← placed,GateCode.toPlacedGate?,dite_eq_left ok]
  rfl

abbrev Symbol := Σ k, Gate k

def original : Set Symbol :=
  {⟨1,Gate.hadamard⟩,⟨1,phase⟩,⟨1,Gate.not⟩,⟨2,Gate.cnot⟩,⟨3,Gate.toffoli⟩}

def reverse (s : Symbol) : Symbol := ⟨s.1,s.2⁻¹⟩
def alphabet : Set Symbol := original ∪ (reverse '' original)
def symbol (p : PlacedGate q) : Symbol := ⟨p.arity,p.gate⟩

theorem finite : alphabet.Finite := by
  have h : original.Finite := by simp [original]
  exact h.union (h.image reverse)

theorem basic_allowed (g : Local q) : symbol (basic g) ∈ original := by
  cases g with
  | h i => rw [basic_h]; exact Set.mem_insert ..
  | t i =>
    change (⟨1,phase⟩ : Symbol) ∈ original
    simp [original]
  | x i => rw [basic_x]; simp [symbol,original]
  | cnot a b e => rw [basic_cnot]; simp [symbol,original]
  | toffoli a b t u v w => rw [basic_toffoli]; simp [symbol,original]

theorem allowed (s : PhysicalStep q) : symbol (physical s) ∈ alphabet := by
  unfold physical
  dsimp only
  split
  · exact Or.inr ⟨_,basic_allowed _,rfl⟩
  · exact Or.inl (basic_allowed _)

theorem isOver (w : Steps q) : Circuit.IsOver alphabet (interpret w) := by
  intro p hp
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hp
  exact allowed s

theorem choose_basic (s : Symbol) (h : s ∈ original) (e : Fin s.1 ↪ Fin q) :
    ∃ g : Local q, basic g = ⟨s.1,s.2,e⟩ := by
  simp only [original,Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · refine ⟨.h (e 0),?_⟩
    rw [basic_h]
    have hw : oneWire (e 0) = e := by ext k; fin_cases k; rfl
    rw [hw]
  · refine ⟨.t (e 0),?_⟩
    have hw : oneWire (e 0) = e := by ext k; fin_cases k; rfl
    simp only [basic,phaseAt,hw]
  · refine ⟨.x (e 0),?_⟩
    rw [basic_x]
    have hw : oneWire (e 0) = e := by ext k; fin_cases k; rfl
    rw [hw]
  · have u : e 0 ≠ e 1 := e.injective.ne (by decide)
    refine ⟨.cnot (e 0) (e 1) u,?_⟩
    rw [basic_cnot]
    have hw : twoWire (e 0) (e 1) u = e := by ext k; fin_cases k <;> rfl
    rw [hw]
  · have u : e 0 ≠ e 1 := e.injective.ne (by decide)
    have v : e 0 ≠ e 2 := e.injective.ne (by decide)
    have w : e 1 ≠ e 2 := e.injective.ne (by decide)
    refine ⟨.toffoli (e 0) (e 1) (e 2) u v w,?_⟩
    rw [basic_toffoli]
    have hw : threeWire (e 0) (e 1) (e 2) u v w = e := by ext k; fin_cases k <;> rfl
    rw [hw]

theorem choose_gate (s : Symbol) (h : s ∈ alphabet) (e : Fin s.1 ↪ Fin q) :
    ∃ g : PhysicalStep q, physical g = ⟨s.1,s.2,e⟩ := by
  rcases h with h|⟨t,h,rfl⟩
  · obtain ⟨g,a⟩ := choose_basic s h e
    exact ⟨stepOf g false,a⟩
  · obtain ⟨g,a⟩ := choose_basic t h e
    exact ⟨stepOf g true,congrArg adjoint a⟩

theorem alphabet_iff (C : Circuit q) :
    Circuit.IsOver alphabet C ↔ ∃ w : Steps q, interpret w = C := by
  refine ⟨?_,fun ⟨w,h⟩ => h ▸ isOver w⟩
  intro h
  induction C with
  | nil => exact ⟨[],rfl⟩
  | cons p C ih =>
    obtain ⟨g,e⟩ := choose_gate (symbol p) (h p (by simp)) p.wires
    obtain ⟨w,t⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨g::w,congrArg₂ List.cons e t⟩

end
end OwfCommit.FrontierCircuit
