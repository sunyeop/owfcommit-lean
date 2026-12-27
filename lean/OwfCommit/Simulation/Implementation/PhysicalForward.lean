import OwfCommit.Simulation.Implementation.ForwardBackend

/-! Exact physical replacement of the padded simulator's emitted instructions.
The replacement alphabet contains just the opcodes used in the round, including
the addressed phase instructions for the two rewind shifts. -/
namespace OwfCommit.SZKPhysicalForward

open ClassicalInteraction GuessCircuitCost Matrix SimulatorCost VerifiedSimulation
open SZKForwardCost
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 500000

open private OwfCommit.GuessCircuitCost.assemble OwfCommit.GuessCircuitCost.interpret_assemble
  OwfCommit.GuessCircuitCost.size_pos OwfCommit.GuessCircuitCost.Backend.forwardOps
  OwfCommit.GuessCircuitCost.Backend.dilationWord OwfCommit.GuessCircuitCost.Backend.unitary
  OwfCommit.GuessCircuitCost.Backend.mapSum_le OwfCommit.GuessCircuitCost.Backend.resources_poly
  from OwfCommit.Binding.GuessCircuitCost

section Local

variable {Γ H : GateSet} {w : ℕ} {O : Type} (source : O → List (Step Γ w))

/-- Occurrence in a source slot, in either direction. -/
def Used (op : Γ.Instruction w) : Prop := ∃ o inverse, (op,inverse) ∈ source o

structure Address (n : ℕ) where
  opcode : Γ.Instruction w
  used : Used source opcode
  width_eq : w = n

/-- The round-specific source alphabet restricts exact synthesis to emitted opcodes. -/
def emitted : GateSet where
  Instruction := Address source
  gate a := a.width_eq ▸ Γ.gate a.opcode

def restrictWord (l : List (Step Γ w)) (used : ∀ s ∈ l, Used source s.1) : List (Step (emitted source) w) :=
  match l with
  | [] => []
  | s :: rest =>
    (⟨s.1,used s List.mem_cons_self,rfl⟩, s.2) ::
      restrictWord rest (fun t ht => used t (List.mem_cons_of_mem s ht))

@[simp] theorem restrictWord_length (l : List (Step Γ w)) (used : ∀ s ∈ l, Used source s.1) :
    (restrictWord source l used).length = l.length := by
  induction l with
  | nil => rfl
  | cons s rest ih => rw [restrictWord, List.length_cons, ih, List.length_cons]

@[simp] theorem run_restrictWord (l : List (Step Γ w)) (used : ∀ s ∈ l, Used source s.1) :
    run (restrictWord source l used) = run l := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
    rw [restrictWord, run, run, ih]
    rfl

def emittedWord (o : O) : List (Step (emitted source) w) :=
  restrictWord source (source o) (fun s hs => ⟨o,s.2,hs⟩)

@[simp] theorem emittedWord_length (o : O) : (emittedWord source o).length = (source o).length :=
  restrictWord_length source _ _

structure Local where
  substitution : Substitution (emitted source) H w
  generation : Step (emitted source) w → ℕ

namespace Local

variable {source} (D : Local (H := H) source)

def code (o : O) : List (Step H w) := D.substitution.decode (emittedWord source o)

def cost (s : Step (emitted source) w) : ℕ := (D.substitution.word s.1).length + D.generation s

def generate (o : O) : ℕ := ((emittedWord source o).map D.generation).sum

theorem code_denotes (o : O) : run (D.code o) = run (source o) := by
  rw [code, D.substitution.run_decode]
  exact run_restrictWord source _ _

theorem code_cost (o : O) : (D.code o).length + D.generate o = ((emittedWord source o).map D.cost).sum := by
  rw [code, D.substitution.length_decode, generate]
  exact List.sum_map_add.symm

theorem code_cost_le (o : O) (q : ℕ) (each : ∀ s ∈ emittedWord source o, D.cost s ≤ q) :
    (D.code o).length + D.generate o ≤ (source o).length * q := by
  rw [D.code_cost]
  simpa [Nat.mul_comm] using (List.sum_le_sum each)

end Local
end Local

private theorem interpret_congr {O : Type} {w : ℕ} {f g : O → Operator w}
    (h : ∀ o, f o = g o) (l : List O) : interpret f l = interpret g l := by
  rw [show f = g from funext h]

section Compiler

variable {A : NativePrograms} {Γ H : GateSet} {P : BitProtocol} (B : Backend A Γ P)

/-- Exact local gate words with a polynomial bound on the length and generation
charge of each emitted instruction. Generation can charge inverse processing separately. -/
structure Compiler where
  localCode : ∀ (V : A.Verifier) (J : Round), Local (H := H) (B.gates V J)
  local_bound : ∀ V, ∃ c k : ℕ, ∀ J op s, s ∈ emittedWord (B.gates V J) op →
    (localCode V J).cost s ≤ c * resourceSize P J (B.allocation V J)^k

namespace Compiler

variable {B} (D : Compiler (H := H) B)

def totalGeneration (V : A.Verifier) (J : Round) (op : Primitive P J (B.layout V J).workspace) : ℕ :=
  B.generate V J op + (D.localCode V J).generate op

theorem primitive_budget (V : A.Verifier) : ∃ c k : ℕ, ∀ J op,
    ((D.localCode V J).code op).length + D.totalGeneration V J op ≤
      c * resourceSize P J (B.allocation V J)^k := by
  obtain ⟨a,k,src⟩ := B.primitive_bound V
  obtain ⟨b,l,dst⟩ := D.local_bound V
  refine ⟨a*(b+1),k+l,fun J op => ?_⟩
  let R := resourceSize P J (B.allocation V J)
  let W := (B.gates V J op).length
  let F := B.generate V J op
  have pos : 1 ≤ R := (OwfCommit.GuessCircuitCost.size_pos J.n J.h J.d).trans (Nat.le_add_right _ _)
  have powPos : 1 ≤ R^l := Nat.one_le_pow _ _ pos
  have one : 1 ≤ (b+1)*R^l := by rw [Nat.add_mul, Nat.one_mul]; omega
  have localCost := (D.localCode V J).code_cost_le op (b * R^l) (dst J op)
  calc
    _ ≤ W * (b * R^l) + F := by dsimp only [totalGeneration, W, F]; omega
    _ ≤ (W+F) * ((b+1)*R^l) := by
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left W (Nat.mul_le_mul_right _ (Nat.le_succ b)))
        (by simpa using Nat.mul_le_mul_left F one)
    _ ≤ _ := by
      have h := Nat.mul_le_mul_right ((b+1)*R^l) (src J op)
      change _ ≤ a*(b+1)*R^(k+l)
      rw [pow_add]
      exact h.trans_eq (by ring)

/-- Installs the forward and phase replacements in exactly the target alphabet. -/
def backend : Backend A H P where
  protocol := B.protocol
  allocation := B.allocation
  allocation_bound := B.allocation_bound
  layout := B.layout
  workspace_bound := B.workspace_bound
  gates V J := (D.localCode V J).code
  action := B.action
  denotes V J op := ((D.localCode V J).code_denotes op).trans (B.denotes V J op)
  generate := D.totalGeneration
  primitive_bound := D.primitive_budget
  other := B.other
  other_bound := B.other_bound
  matched_semantics := B.matched_semantics
  match_semantics := B.match_semantics
  zero_semantics := B.zero_semantics

/-- Both the coherent forward unitary and the resulting circuit effects are unchanged. -/
theorem physical_eq (V : A.Verifier) (J : Round) : D.backend.physical V J = B.physical V J := by
  change (B.layout V J).circuit (OwfCommit.GuessCircuitCost.Backend.unitary D.backend V J) =
    (B.layout V J).circuit (OwfCommit.GuessCircuitCost.Backend.unitary B V J)
  congr 1
  apply Subtype.ext
  change run (OwfCommit.GuessCircuitCost.Backend.dilationWord D.backend V J) =
    run (OwfCommit.GuessCircuitCost.Backend.dilationWord B V J)
  unfold OwfCommit.GuessCircuitCost.Backend.dilationWord
  rw [OwfCommit.GuessCircuitCost.interpret_assemble _ _ (D.backend.denotes V J),
    OwfCommit.GuessCircuitCost.interpret_assemble _ _ (B.denotes V J)]
  rfl

end Compiler
end Compiler

section Canonical

attribute [local irreducible] SZKPhaseBackend.tape SZKSimulatorDilation.tapeInstrument

variable {A : NativePrograms} {G H : GateSet} {P : BitProtocol}
  (S : SZKForwardBackend.Canonical A G P)

/-- Physical words for the original lifted forward gates and emitted phase gates. -/
abbrev Realization := Compiler (H := H) S.backend

namespace Realization

variable (D : Realization (H := H) S)

theorem forward_slot_denotes (V : A.Verifier) (J : Round) (op : ForwardOp P J.n J.h) :
    run ((D.localCode V J).code (.inl op)) = run (S.toForward.code V J op) := by
  rw [(D.localCode V J).code_denotes]
  change run ((S.toForward.code V J op).map SZKPhaseGates.otherStep) = _
  exact SZKPhaseGates.run_other _

/-- The independent forward certificate, with its code running in the target alphabet. -/
def toForward : SZKPhaseBackend.Forward A H P where
  protocol := S.toForward.protocol
  allocation := S.toForward.allocation
  allocation_bound := S.toForward.allocation_bound
  width_bound := S.toForward.width_bound
  code V J op := (D.localCode V J).code (.inl op)
  initialized V J := by
    have h := S.toForward.initialized V J
    unfold SZKPhaseBackend.ForwardInitialized at h ⊢
    dsimp only at h ⊢
    have e := interpret_congr (forward_slot_denotes S D V J) (forward P J.n J.h)
    exact (congrArg (fun (U : Operator (J.d * (S.backend.layout V J).workspace)) =>
      U * (S.backend.layout V J).zeroInput) e).trans h
  generate V J op := D.totalGeneration V J (.inl op)
  forward_bound V := by
    obtain ⟨c,k,bound⟩ := D.primitive_budget V
    exact ⟨c,k,fun J op => bound J (.inl op)⟩
  other := S.toForward.other
  other_bound := S.toForward.other_bound

/-- The rewind backend also replaces its phase primitives inside the target alphabet. -/
def backend : Backend A H P := Compiler.backend D

theorem physical_eq (V : A.Verifier) (J : Round) :
    (backend S D).physical V J = S.backend.physical V J := Compiler.physical_eq D V J

def forwardWord (V : A.Verifier) (J : Round) :=
  (forward P J.n J.h).flatMap ((toForward S D).code V J)

theorem forwardWord_denotes (V : A.Verifier) (J : Round) :
    run (forwardWord S D V J) = run ((forward P J.n J.h).flatMap (S.toForward.code V J)) := by
  change run (OwfCommit.GuessCircuitCost.assemble ((toForward S D).code V J) (forward P J.n J.h)) =
    run (OwfCommit.GuessCircuitCost.assemble (S.toForward.code V J) (forward P J.n J.h))
  rw [OwfCommit.GuessCircuitCost.interpret_assemble _ _ (fun _ => rfl),
    OwfCommit.GuessCircuitCost.interpret_assemble _ _ (fun _ => rfl)]
  exact interpret_congr (forward_slot_denotes S D V J) _

def forwardCost (V : A.Verifier) (J : Round) : ℕ :=
  (forwardWord S D V J).length + ((forward P J.n J.h).map ((toForward S D).generate V J)).sum

theorem forwardCost_sum (V : A.Verifier) (J : Round) : forwardCost S D V J =
  ((forward P J.n J.h).map fun op => ((toForward S D).code V J op).length +
    (toForward S D).generate V J op).sum := by
  rw [forwardCost, forwardWord, List.length_flatMap, List.sum_map_add]

/-- The total charge for all assembled forward gates and their generation is
polynomial in the round size, which counts the logarithmic private dimension. -/
theorem forward_polynomial (V : A.Verifier) : ∃ c k : ℕ, ∀ J : Round,
    forwardCost S D V J ≤ c * J.size^k := by
  obtain ⟨c,k,hc⟩ := (toForward S D).forward_bound V
  obtain ⟨a,l,ha⟩ := forward_length_poly P S.toForward.protocol
  obtain ⟨b,m,hb⟩ := OwfCommit.GuessCircuitCost.Backend.resources_poly S.backend V
  refine ⟨a*(c*b^k),l+m*k,fun J => ?_⟩
  have localSum := OwfCommit.GuessCircuitCost.Backend.mapSum_le (forward P J.n J.h) _ _ (hc J)
  have res := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (hb J) k)
  calc
    _ ≤ (forward P J.n J.h).length * (c * resourceSize P J (S.toForward.allocation V J)^k) := by
      rw [forwardCost_sum]
      exact localSum
    _ ≤ a * J.size^l * (c * (b*J.size^m)^k) := Nat.mul_le_mul (ha ..) res
    _ = a*(c*b^k) * J.size^(l+m*k) := by rw [pow_add, mul_pow, pow_mul]; ring

end Realization
end Canonical
end
end OwfCommit.SZKPhysicalForward
