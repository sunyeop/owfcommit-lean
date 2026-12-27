import OwfCommit.Extraction.SenderMemory.Family

/-! Closing controller for the sender memory. It is a fixed family of
plans, independent of the encoding and scale of its caller. -/
namespace OwfCommit.SenderMemoryEndpoint
open ClassicalInteraction PublicHashKey IndexedWireHash
open SenderMachine (Program width memory)
open KeyInjection (Tape)
open FairTapeMachine (WidthCode)
open SenderMemoryInstance (Query Case valid script pos inputWord)
open SenderMemoryModel (sender protocol)
open SenderMemoryScript (run)
open ResponseSamplerLocal (constant)
open MeasuredProgramPlan (Plan Bounded)
open ResponseSamplerLink (Final)
open ResponseSamplerData (Serves)
open MeasuredProgramSpec (record)
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin
open WordAlgorithmHistory (History)
open StackProgramCode (Word)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (H : Program)

def program (x : Query I f) (k : ℕ) :
    Plan (Option (Bits (F.width x.n))) (memory H x.n) k :=
  if h : valid H x = true then
    run (SenderMemoryFamily.family hf C W H ⟨x,h⟩) k
  else constant none

def charge (x : Query I f) :=
  if h : valid H x = true then SenderMemoryFamily.cost hf C W H ⟨x,h⟩ else 0

section
variable (n : ℕ) (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n))
    (tape : Tape (ProtocolGrid.schedule I.wire f) n) (a : Bits (F.width n))
    (entry : Option (Bits (F.width n))) (t : Transcript) (c : Message) (pol : Bool)
    (positive : 1 ≤ n)
def plan (_blank : Fin (memory H n)) (k : ℕ) :
    Plan (Option (Bits (F.width n))) (memory H n) k :=
  program hf C W H ⟨n,i,tape,a,entry,t,c,pol,positive⟩ k

def cost := charge hf C W H ⟨n,i,tape,a,entry,t,c,pol,positive⟩

theorem bounded (blank : Fin (memory H n)) {k : ℕ}
    (enough : cost hf C W H n i tape a entry t c pol positive ≤ k) :
    Bounded (plan hf C W H n i tape a entry t c pol positive blank k) 6 := by
  unfold plan program
  unfold cost charge at enough
  split
  · rename_i h
    rw [dite_eq_left h] at enough
    exact SenderMemoryFamily.bounded hf C W H _ enough
  · exact ResponseSamplerLocal.bounded_constant 6 none

theorem final (blank : Fin (memory H n)) {k : ℕ} (small : 1 ≤ k) (size : width H n ≤ k) :
    Final Eq (plan hf C W H n i tape a entry t c pol positive blank k) 6
      (UniformCollisionReadout.terminalCode I f (sender I f H n) (ExchangeGrammar.rule I.wire f)
        n i (SenderMemoryDilation.implementation (protocol I f) H n) pol positive blank
        tape a entry t c) := by
  let q : Query I f := ⟨n,i,tape,a,entry,t,c,pol,positive⟩
  change Final Eq (program hf C W H q k) 6 (script H q blank)
  by_cases h : valid H q = true
  · rw [program,dite_eq_left h]
    exact SenderMemoryFamily.final hf C W H ⟨q,h⟩ blank small size
  · rw [program,dite_eq_right h,SenderMemoryInstance.missing H q blank h]
    exact ResponseSamplerLink.none_final rfl

end
variable {X : Type} {r n k : X → ℕ} {u : X → Word}
    (i : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x)))
    (tape : ∀ x, Tape (ProtocolGrid.schedule I.wire f) (n x))
    (a : ∀ x, Bits (F.width (n x))) (entry : ∀ x, Option (Bits (F.width (n x))))
    (t : X → Transcript) (c : X → Message) (pol : X → Bool) (positive : ∀ x, 1 ≤ n x)

theorem cost_poly (N : Poly r n) (J : Poly r (fun x => (i x).val))
    (Z : Poly r (fun x => (List.ofFn (tape x)).length))
    (V : Poly r (fun x => F.width (n x)))
    (T : Poly r (fun x => (WordAlgorithmTrace.record (t x)).length))
    (U : Poly r (fun x => (c x).length)) :
    Poly r (fun x => cost hf C W H (n x) (i x) (tape x) (a x) (entry x) (t x) (c x) (pol x)
      (positive x)) := by
  let q := fun x => (⟨n x,i x,tape x,a x,entry x,t x,c x,pol x,positive x⟩ : Query I f)
  have len : Poly r (fun x => SenderMemoryInstance.size (q x)) := by
    have S := (((N.add J).add Z).add V).add (V.add (const r 1))
    apply ((const r 3).mul (((S.add T).add U).add (const r 32))).mono
    intro x
    have b := TerminalTableInput.length (n x) (i x).val (List.ofFn (tape x))
      (List.ofFn (a x)) (record (entry x)) (t x) (c x) (pol x)
    unfold SenderMemoryInstance.size inputWord
    dsimp only [q]
    simpa only [record,List.length_cons,List.length_ofFn] using b
  obtain ⟨m,l,g⟩ := SenderMemoryFamily.cost_poly hf C W H
  apply ((const r m).mul ((len.add (const r 1)).pow l)).mono
  intro x
  change charge hf C W H (q x) ≤ _
  unfold charge
  split
  · rename_i h
    exact g ⟨q x,h⟩
  · exact Nat.zero_le _

theorem serves (blank : ∀ x, Fin (memory H (n x))) (input : Fits r u)
    (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val))
    (Z : Computes r u (fun x => List.ofFn (tape x)))
    (V : Computes r u (fun x => List.ofFn (a x)))
    (E : Computes r u (fun x => record (entry x)))
    (T : History r u t) (U : Computes r u c) (O : Computes r u (fun x => [pol x]))
    (K : Computes r u (digits k)) :
    Serves r u (fun x => plan hf C W H (n x) (i x) (tape x) (a x) (entry x)
      (t x) (c x) (pol x) (positive x) (blank x) (k x)) (fun _ => 6) (fun _ => record) := by
  let q := fun x => (⟨n x,i x,tape x,a x,entry x,t x,c x,pol x,positive x⟩ : Query I f)
  have test := QueryReadout.terminal hf C W (i := i) (tape := tape) (a := a) (entry := entry)
    (fun x => pos H (q x)) input N J T Z V E
  have check : WordAlgorithmPredicate.Checks r u (fun x => valid H (q x) = true) := by
    apply test.output
    intro x
    change [valid H (q x)] = [decide (valid H (q x) = true)]
    simp
  have source : Computes r u (fun x => inputWord (q x)) :=
    TerminalTableInput.collect input N J Z V E T U O
  change Serves r u (fun x => program hf C W H (q x) (k x)) _ _
  refine TerminalTableSwitch.branch (p := fun x => width H (n x))
    check (HonestImplementationBits.width input V) ?_ ?_
  · let Y := {x // valid H (q x) = true}
    let f' := fun y : Y => (⟨q y.val,y.property⟩ : Case I f H)
    have eq : (fun y : Y => program hf C W H (q y.val) (k y.val)) =
        (fun y : Y => run (SenderMemoryFamily.family hf C W H (f' y)) (k y.val)) := by
      funext y
      exact dite_eq_left y.property
    rw [eq]
    let proj := fun y : Y => y.val
    exact SenderMemoryFamily.serves hf C W H f' (Poly.restrict input proj)
      (source.restrict proj) (K.restrict proj)
  · intro x h
    exact dite_eq_right h

end
end OwfCommit.SenderMemoryEndpoint
