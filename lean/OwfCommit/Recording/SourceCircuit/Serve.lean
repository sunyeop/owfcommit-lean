import OwfCommit.Recording.SourceCircuit.End
import OwfCommit.Recording.SourceCircuit.Control
import OwfCommit.Recording.SourceCircuit.Parse
import OwfCommit.Recording.ResponseSampler.Word

/-! Uniform terminal generation with a single reachable-size guard. -/
namespace OwfCommit.SourceCircuit
open StackProgramCode WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin
open WordAlgorithmRelease (literal)
open WordAlgorithmHistory (History)
open WordAlgorithmPredicate (natLt)
open MeasuredProgramSpec (record)
open ResponseSamplerData (Serves Access)
open ResponseSamplerCompose (fixed transform)
open ResponseSamplerOption (servesFlag)
open FiniteGateSet (basis)
open ClassicalInteraction PublicHashKey IndexedWireHash
open SenderMemoryModel (Position protocol sender)
open SenderMemoryEffects (obs)
open SenderMemoryDilation (implementation)
open RepairOperation (Exact ipull)
open TrialSubspace (Run idle changeLabel eval_changeLabel)
open MeasuredProgramPlan (eval)
open TerminalLiftSource (resets_read)
open FairTapeMachine (WidthCode)
open SenderMachine (Program width memory)
open HeavyFreshTrial (Opened)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 2500
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] ProtocolGrid.schedule

variable {X : Type} {r k L : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (H : Program) {q : X → Request I f}
    (fit : ∀ x, width H (q x).n ≤ k x)
    (cap : ∀ x, limit hf C W H (q x).n (q x).i.val (L x) ≤ k x)
    (positive : ∀ x, 1 ≤ (q x).n)
    (input : Fits r u)
    (N : Computes r u (digits fun x => (q x).n))
    (J : Computes r u (digits fun x => (q x).i.val))
    (T : History r u (fun x => (q x).t))
    (U : Computes r u (fun x => (q x).c))
    (O : Computes r u (fun x => [(q x).sign]))
    (K : Computes r u (digits k)) (B : Computes r u (digits L))

include hf C W input N J T U B in
theorem choose_row : Computes r u (fun x => [(candidate H (q x) (L x)).isSome]) := by
  have code := parseFlag (R := ExchangeGrammar.rule I.wire f)
    (S := fun x => sender I f H (q x).n) (i := fun x => (q x).i)
    hf C W (fun x => pos H (q x)) input N J T
  have len := plus input (HonestImplementationBits.len input T) (HonestImplementationBits.len input U)
  apply (WordAlgorithmBit.byBit input (natLt input B len) (literal input [false]) code).output
  intro x
  change (if decide (L x < (WordAlgorithmTrace.record (q x).t).length + (q x).c.length)
    then [false] else [(parsed H (q x)).isSome]) = _
  by_cases a : (WordAlgorithmTrace.record (q x).t).length + (q x).c.length ≤ L x
  · simp [candidate,a,Nat.not_lt.mpr a]
  · simp [candidate,a,Nat.lt_of_not_ge a]

include input N J T U O K in
theorem base_serves (D : ∀ x, Available H (q x) (L x)) :
    Serves r u (fun x => (base hf C W H (q x) (L x) (cap x) (D x)).plan)
      (fun _ => 6) (fun _ => record) := by
  let empty := literal input []
  exact serves hf C W H (fun x => ⟨q x,(D x).val⟩) input
    (TerminalTableInput.collect input N J empty empty empty T U O) K

include input N J T U O K B in
theorem root_serves :
    Serves r u (fun x => (rootLast hf C W H (q x) (L x) (fit x) (cap x) (positive x)).plan)
      (fun _ => 8) (fun _ => record) := by
  have P := (SenderCircuitUniform.sizes H input N).1
  have M := (IndexedHashCircuitEval.widths C input N).2.1
  unfold rootLast rootRead
  dsimp only
  refine erased_serves _ (fun _ => 0) fit input P K (zero_bits input P) ?_
  apply servesFlag (o := fun x => candidate H (q x) (L x))
    (choose_row hf C W H (q := q) input N J T U B)
  · intro Y s v a D G eq
    simp only [eq,Option.elim_some]
    have base_ok := base_serves hf C W H (q := fun y => q (a y))
      (fun y => cap (a y)) G.fit (G.get N) (G.get J) (G.get T) (G.get U) (G.get O) (G.get K) D
    have V := ResponseSamplerWord.publicCode hf C W H
      (fun y => pos H (q (a y))) (fun y => (D y).val) (fun y => positive (a y))
      G.fit (G.get N) (G.get J) (G.get T)
    apply transform (fun y => wordOf (UnlistedOpening.publicWord
      (D y).val (positive (a y)))) base_ok
    intro Z w z b result F₀ data
    exact attach_word (y := result) F₀.fit ((G.trans F₀).get M) (F₀.get V) data
  · intro Y s v a G eq
    simp only [eq,Option.elim_none]
    exact fixed (missing G.fit (G.get M))

include input N J T U O K B in
theorem source_serves
    (h : ∀ x, (ProtocolGrid.schedule I.wire f).normal (q x).n = true)
    (enc : ∀ x, Opened I f (q x).n → Word) (abort : Computes r u (fun x => enc x none))
    (report : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (a : Y → X)
      (D : ∀ y, Second I f H (q (a y)).n (q (a y)).i (pos H (q (a y))))
      (result : ∀ y, Option (Bits (width H (q (a y)).n+1))),
      Access r u s v a → Computes s v (fun y => record (result y)) →
      Computes s v (fun y => enc (a y) (outcome H (pos H (q (a y))) (D y)
        (h (a y)) (positive (a y)) (result y)))) :
    Serves r u (fun x => (sourceLast hf C W H (q x) (L x) (fit x) (cap x)
      (h x) (positive x) 0).plan) (fun _ => 8) enc := by
  have P := (SenderCircuitUniform.sizes H input N).1
  unfold sourceLast sourceRead
  apply servesFlag (o := fun x => candidate H (q x) (L x))
    (choose_row hf C W H (q := q) input N J T U B)
  · intro Y s v a D G eq
    simp only [eq,Option.elim_some]
    have base_ok := base_serves hf C W H (q := fun y => q (a y))
      (fun y => cap (a y)) G.fit (G.get N) (G.get J) (G.get T) (G.get U) (G.get O) (G.get K) D
    have done := erased_serves _ (fun _ => 0) (fun y => fit (a y))
      G.fit (G.get P) (G.get K) (G.get (zero_bits input P)) base_ok
    apply transform (fun y => outcome H (pos H (q (a y))) (D y).val (h (a y))
      (positive (a y))) done
    intro Z w z b result F₀ data
    exact report _ (fun j => (D (b j)).val) result (G.trans F₀) data
  · intro Y s v a G eq
    simp only [eq,Option.elim_none]
    exact fixed (G.get abort)

end
end OwfCommit.SourceCircuit
