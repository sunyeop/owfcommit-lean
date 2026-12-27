import OwfCommit.Extraction.SenderMemory.Compile
import OwfCommit.Extraction.SenderMemory.Model
import OwfCommit.Extraction.SenderMemory.Instance
import OwfCommit.Extraction.TerminalTable.Switch

/-! One script family across all valid inputs, chosen once using its
finite compiler. No environment-width restriction is imposed on
the purely classical closing query. -/
namespace OwfCommit.SenderMemoryFamily
open SenderMemoryInstance (Query Case pos field inputWord script)
open SenderMemoryScript (Script Built run)
open SenderMemoryModel (model)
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
set_option maxHeartbeats 1800000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (H : Program)

abbrev schedule (I : Index F) (f : FunctionFamily d) (H : Program) :=
  ∀ q : Case I f H, Script (width H q.val.n) (F.width q.val.n)

def bytes (q : Case I f H) := inputWord q.val
def scale (q : Case I f H) := SenderMemoryInstance.size q.val

def Good (S : schedule I f H) : Prop :=
  Built (scale H) (bytes H) S ∧
    ∀ q, (S q).prepare = prepareWord H q.val.n q.val.t q.val.c ∧
      Checks (model H (pos H q.val) (field H q) q.val.positive q.val.a (!q.val.pol)) (S q)
include hf C W in
theorem exists_script : ∃ S : schedule I f H, Good H S := by
  obtain ⟨input,R,N,J,_,V,_,T,U,O⟩ := TerminalTableInput.extract
    (fun q : Case I f H => q.val.n) (fun q => q.val.i.val)
    (fun q => List.ofFn q.val.tape) (fun q => List.ofFn q.val.a)
    (fun q => record q.val.entry) (fun q => q.val.t) (fun q => q.val.c) (fun q => q.val.pol)
  have neg : Computes (scale H) (bytes H) (fun q : Case I f H => [!q.val.pol]) := by
    apply (WordAlgorithmBit.byBit input O (WordAlgorithmRelease.literal input [false])
      (WordAlgorithmRelease.literal input [true])).output
    intro q
    cases q.val.pol <;> rfl
  exact SenderMemoryCompile.build hf C W H (i := fun q : Case I f H => q.val.i)
    (fun q => pos H q.val) (field H) (fun q => q.val.positive)
    (fun q => q.val.a) (fun q => !q.val.pol)
    input R N J V T U neg (SenderMemoryInstance.transcript H)

def family : schedule I f H := Classical.choose (exists_script hf C W H)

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

theorem final (q : Case I f H) (blank : Fin (memory H q.val.n)) {k : ℕ}
    (small : 1 ≤ k) (o : width H q.val.n ≤ k) :
    Final Eq (run (family hf C W H q) k) 6 (script H q.val blank) := by
  let K := k + cost hf C W H q
  have large := small.trans (Nat.le_add_right k (cost hf C W H q))
  have O := o.trans (Nat.le_add_right k (cost hf C W H q))
  have B := (Classical.choose_spec (TerminalTable.budget (fits H) (good hf C W H).1)).2
    q K (Nat.le_add_left ..)
  obtain ⟨ok,check⟩ := (good hf C W H).2 q
  rw [SenderMemoryInstance.success H q blank]
  intro test none
  rw [SenderMemoryRepad.equal _ small large o O]
  exact SenderMemoryModel.correct H (pos H q.val) (field H q) q.val.positive q.val.a q.val.pol
    blank (family hf C W H q) ok check K B.2 test none

theorem serves {X : Type} {r k : X → ℕ} {u : X → Word}
    (q : X → Case I f H) (input : Fits r u)
    (src : Computes r u (fun x => bytes H (q x))) (K : Computes r u (digits k)) :
    Serves r u (fun x => run (family hf C W H (q x)) (k x)) (fun _ => 6) (fun _ => record) :=
  TerminalTableSwitch.rebase q (fits H) (reads H) (good hf C W H).1 input
    (WordAlgorithmFlush.fits_of_computes src input) src K

end
end OwfCommit.SenderMemoryFamily
