import OwfCommit.Recording.SourceCircuit.Compile
import OwfCommit.Recording.SourceCircuit.Reset
import OwfCommit.Extraction.TerminalTable.Input
import OwfCommit.Extraction.TerminalTable.Switch

/-! A universal measured family indexed by valid second rows.
The offline packet omits the tape, which the six words never inspect. -/
namespace OwfCommit.SourceCircuit
open ClassicalInteraction
open SenderMemoryModel (Position protocol sender)
open KeyInjection (Tape)
open TrialSubspace (Run)
open RepairOperation (Exact)
open TerminalLiftSource (resets_read resets_map)
open SenderMemoryScript (Script Built run)
open SenderMemoryActual (prepareWord)
open SenderMemoryRow (Checks)
open SenderMachine (Program width memory)
open PublicHashKey IndexedWireHash
open FairTapeMachine (WidthCode)
open StackProgramCode WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin
open MeasuredProgramSpec (record)
open MeasuredProgramPlan (Bounded eval)
open ResponseSamplerLink (Final)
open ResponseSamplerData (Serves)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (H : Program)

structure Request (I : Index F) (f : FunctionFamily d) where
  n : ℕ
  i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n)
  tape : Tape (ProtocolGrid.schedule I.wire f) n
  t : Transcript
  c : Message
  sign : Bool

def pos (q : Request I f) : Position I f H q.n :=
  ⟨q.tape,q.t,q.c,(sender I f H q.n).initial⟩

abbrev Case (I : Index F) (f : FunctionFamily d) (H : Program) :=
  Σ x : Request I f, Second I f H x.n x.i (pos H x)

abbrev Scripts (I : Index F) (f : FunctionFamily d) (H : Program) :=
  ∀ q : Case I f H, Script (width H q.1.n) (width H q.1.n + 1)

def bytes (q : Case I f H) :=
  TerminalTableInput.packet q.1.n q.1.i.val [] [] [] q.1.t q.1.c q.1.sign

def scale (q : Case I f H) := (bytes H q).length

def Good (S : Scripts I f H) : Prop :=
  Built (scale H) (bytes H) S ∧
    ∀ q, (S q).prepare = prepareWord H q.1.n q.1.t q.1.c ∧
      PairChecks (pairModel H (pos H q.1) q.2 (!q.1.sign)) (S q)

include hf C W in
theorem exists_script : ∃ S : Scripts I f H, Good H S := by
  obtain ⟨input,R,N,J,_,_,_,T,U,O⟩ := TerminalTableInput.extract
    (fun q : Case I f H => q.1.n) (fun q => q.1.i.val)
    (fun _ => []) (fun _ => []) (fun _ => []) (fun q => q.1.t)
    (fun q => q.1.c) (fun q => q.1.sign)
  have neg : Computes (scale H) (bytes H) (fun q : Case I f H => [!q.1.sign]) := by
    apply (WordAlgorithmBit.byBit input O (WordAlgorithmRelease.literal input [false])
      (WordAlgorithmRelease.literal input [true])).output
    intro q
    cases q.1.sign <;> rfl
  exact build_pair hf C W H (i := fun q : Case I f H => q.1.i)
    (fun q => pos H q.1) (fun q => q.2) (fun q => !q.1.sign) input R N J T U neg

def family : Scripts I f H := Classical.choose (exists_script hf C W H)

theorem good : Good H (family hf C W H) := Classical.choose_spec (exists_script hf C W H)

theorem fits : Fits (scale (I := I) (f := f) H) (bytes H) := self _

theorem reads : Computes (scale (I := I) (f := f) H) (bytes H) (digits (scale H)) :=
  (identity _ _).seq (WordAlgorithmLength.length (fits H))

def cost : Case I f H → ℕ :=
  Classical.choose (TerminalTable.budget (fits H) (good hf C W H).1)

theorem cost_poly : Poly (scale H) (cost hf C W H) :=
  (Classical.choose_spec (TerminalTable.budget (fits H) (good hf C W H).1)).1
theorem bounded (q : Case I f H) {k : ℕ} (enough : cost hf C W H q ≤ k) :
    Bounded (run (family hf C W H q) k) 6 :=
  ((Classical.choose_spec (TerminalTable.budget (fits H) (good hf C W H).1)).2 q k enough).1

theorem account (q : Case I f H) {k : ℕ} (enough : cost hf C W H q ≤ k) :
    SenderMemoryRow.account (family hf C W H q) k :=
  ((Classical.choose_spec (TerminalTable.budget (fits H) (good hf C W H).1)).2 q k enough).2

theorem serves {X : Type} {r k : X → ℕ} {u : X → Word}
    (q : X → Case I f H) (input : Fits r u)
    (src : Computes r u (fun x => bytes H (q x))) (K : Computes r u (digits k)) :
    Serves r u (fun x => run (family hf C W H (q x)) (k x)) (fun _ => 6) (fun _ => record) :=
  TerminalTableSwitch.rebase q (fits H) (reads H) (good hf C W H).1 input
    (WordAlgorithmFlush.fits_of_computes src input) src K

def six (q : Case I f H) {k : ℕ} (enough : cost hf C W H q ≤ k) :
    Run (Option (Bits (width H q.1.n+1))) (memory H q.1.n) k 6 :=
  ⟨run (family hf C W H q) k, bounded hf C W H q enough⟩

theorem six_correct (q : Case I f H) {k : ℕ} (enough : cost hf C W H q ≤ k)
    (blank : Fin (memory H q.1.n)) (test : Option (Bits (width H q.1.n+1)) → Bool)
    (h : test none = false) :
    eval (six hf C W H q enough).plan 6 [] (SenderMemoryEffects.obs test) =
      RepairOperation.ipull (pairedRead H (pos H q.1) q.2 (!q.1.sign) blank)
        (SenderMemoryEffects.obs test) := by
  obtain ⟨prep,ok⟩ := (good hf C W H).2 q
  exact measured_pair H (pos H q.1) q.2 (!q.1.sign) blank _ prep ok k
    (account hf C W H q enough) test h

theorem six_exact (q : Case I f H) {k : ℕ} (enough : cost hf C W H q ≤ k)
    (fit : width H q.1.n ≤ k) (blank : Fin (memory H q.1.n)) :
    Exact (Function.Embedding.refl _) (erased (six hf C W H q enough) blank fit).plan 8
      (pairedRead H (pos H q.1) q.2 (!q.1.sign) blank) :=
  erased_exact _ _ _ _ (resets_map (resets_read _ _) _) none (six_correct hf C W H q enough blank)

end
end OwfCommit.SourceCircuit
