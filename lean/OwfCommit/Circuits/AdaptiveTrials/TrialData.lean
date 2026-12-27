import OwfCommit.Recording.RootCircuit.Reorder
import OwfCommit.Recording.TrialWires.Finish
import OwfCommit.Recording.Roots.RootRepairGate
import OwfCommit.Recording.TrialSubspace.Gram
import OwfCommit.Recording.TrialSubspace.Relation
import OwfCommit.Recording.ResponseSampler.Data
import OwfCommit.Circuits.Wiring.Commands

/-! A recorded trial has a physical word for the whole fine outcome,
and a fixed family of readable wires for the requested classical value. -/
namespace OwfCommit.AdaptiveTrialData

open ClassicalInteraction FiniteGateSet
open CoherentSimulationPad (port zeros port_basis memory)
open TrialWireLayout (Recorded)
open TrialWireNested (Tag)
open TrialWireFinish (CoarseBits)
open RepairOperation (Exact)
open WordAlgorithmCalc WordAlgorithmJoin
open WordAlgorithmTable (Given)
open StackProgramCode (Word)
open StackProgramUnary (ones)
open VerifierInputList (Commands)
open GateStream (rawStep)
open MeasuredProgramPlan (Plan)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false

structure Device (p q : ℕ) where
  j : ℕ
  word : OpeningControlledGate.Word (p+j)
  read : Fin q ↪ Fin j
  base : ℕ
  span : ∀ i, (read i).val = base+i.val
  fits : base+q ≤ j

structure Built {Y : Type} (r : Y → ℕ) (u : Y → Word) {p q : Y → ℕ}
    (D : ∀ i, Device (p i) (q i)) : Prop where
  offset : Computes r u (digits fun i => (D i).base)
  width : Computes r u (digits fun i => (D i).j)
  commands : Commands r u (fun i => (D i).word.map rawStep)
  wires : Given r u q (fun i l => ones ((D i).read l).val)

variable {d p q k t : ℕ} {X Z : Type} [Fintype X]

def Tagged (D : Device p q) (dim : 2^p = d) (J : Instrument X d) (code : X → Bits q) : Prop :=
  ∃ tag : Tag J D.j, Recorded J dim tag D.word ∧
    ∀ x i, tag ⟨x,i⟩ ∘ D.read = code x

theorem zero_port (p : ℕ) : port (p := p) rfl (zeros 0) = Function.Embedding.refl (Fin (2^p)) := by
  apply Function.Embedding.ext
  intro i
  rw [port_basis]
  have eq : Fin.append (memory (p := p) rfl i) (zeros 0) = (basis p).symm i := by
    funext b
    exact Fin.append_left (memory (p := p) rfl i) (zeros 0) b
  rw [eq]
  exact (basis p).apply_symm_apply i

theorem exact_zero (P : Plan X (2^p) k) (I : Instrument X (2^p))
    (h : Exact (Function.Embedding.refl _) P t I) :
    Exact (port (p := p) rfl (zeros 0)) P t I := by
  rw [zero_port]
  exact h

theorem same {D : ℕ} (P : Plan X D k) (e : Fin d ↪ Fin D) (I : Instrument X d)
    (ok : Exact e P t I) : TrialSubspace.Same (RootCircuitFine.fine P e t I ok) I :=
  RootCircuitFine.fine_pull P e t I ok

theorem coarse {j : ℕ} (J : Instrument X d) (tag : Tag J j) (f : Option X → Z)
    (code : Z ↪ Bits q) (r : Fin q ↪ Fin j) (blank : code (f none) = zeros q)
    (bits : ∀ x a, tag ⟨x,a⟩ ∘ r = code (f (some x))) :
    CoarseBits J tag (TrialSubspace.Bank.label J f) code r := by
  intro y
  obtain ⟨⟨i,b⟩,rfl⟩ := (InstrumentDilation.coordinate J).surjective y
  change TrialWireNested.label J tag (finProdFinEquiv.symm
    (finProdFinEquiv (i,InstrumentDilation.index J b))).2 ∘ _ = _
  rw [Equiv.symm_apply_apply,TrialWireNested.label_at]
  simp only [TrialSubspace.Bank.label,Function.comp_apply,TrialDilation.readLabel,
    Equiv.symm_apply_apply]
  cases b with
  | none =>
    rw [Option.map_none,blank]
    funext l
    exact OpeningNativeControl.bits_data false (zeros j) (r l)
  | some z =>
    rcases z with ⟨x,a⟩
    funext l
    exact (OpeningNativeControl.bits_data true (tag ⟨x,a⟩) (r l)).trans
      (congrFun (bits x a) l)

theorem local_read {A : Type} [Fintype A] {j : ℕ} (J : Instrument (Option A) d)
    (tag : Tag J j) (code : Option A ↪ Bits q) (r : Fin q ↪ Fin j)
    (blank : code none = zeros q) (bits : ∀ x a, tag ⟨x,a⟩ ∘ r = code x) :
    CoarseBits J tag (RootRepairGate.localRead J id) code r :=
  coarse J tag Option.join code r blank bits

end
end OwfCommit.AdaptiveTrialData
