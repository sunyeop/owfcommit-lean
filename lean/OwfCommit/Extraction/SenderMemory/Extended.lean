import OwfCommit.Extraction.SenderMemory.Endpoint
import OwfCommit.Circuits.MeasuredPrograms.ExtendCode
import OwfCommit.Recording.Controller.Routines

/-! Closing on the persistent sender register while the extra private
registers are initialized in the canonical all-zero slot. -/
namespace OwfCommit.SenderMemoryExtended
open MeasuredProgramExtend (extend)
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

section
variable (n : ℕ) (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n))
    (tape : Tape (ProtocolGrid.schedule I.wire f) n) (a : Bits (F.width n))
    (entry : Option (Bits (F.width n))) (t : Transcript) (c : Message) (pol : Bool)
    (positive : 1 ≤ n)

def plan (blank : Fin (memory H n)) (j l k : ℕ) :=
  extend j l (SenderMemoryEndpoint.plan hf C W H n i tape a entry t c pol positive blank k)

theorem bounded (blank : Fin (memory H n)) (j l : ℕ) {k : ℕ}
    (enough : SenderMemoryEndpoint.cost hf C W H n i tape a entry t c pol positive ≤ k) :
    Bounded (plan hf C W H n i tape a entry t c pol positive blank j l k) 6 :=
  MeasuredProgramExtend.bounded j l _
    (SenderMemoryEndpoint.bounded hf C W H n i tape a entry t c pol positive blank enough)

theorem final (blank : Fin (memory H n)) (j l : ℕ) {k : ℕ} (small : 1 ≤ k) (size : width H n ≤ k) :
    Final (fun A B => A = RecorderControllerNative.slice
        (TrialWireValid.start (p := width H n) (d := memory H n) rfl j l) B)
      (plan hf C W H n i tape a entry t c pol positive blank j l k) 6
      (UniformCollisionReadout.terminalCode I f (sender I f H n) (ExchangeGrammar.rule I.wire f)
        n i (SenderMemoryDilation.implementation (protocol I f) H n) pol positive blank
        tape a entry t c) := by
  intro test none
  have h := SenderMemoryEndpoint.final hf C W H n i tape a entry t c pol positive blank small size
  refine (h test none).trans ?_
  unfold plan
  symm
  let e := TrialWireValid.start (p := width H n) (d := memory H n) rfl j l
  let P := SenderMemoryEndpoint.plan hf C W H n i tape a entry t c pol positive blank k
  refine (MeasuredProgramExtend.eval_extend j l P 6 (fun x => if test x then 1 else 0)).trans ?_
  apply congrArg (MeasuredProgramPlan.eval P 6 [])
  funext x
  cases test x
  · rfl
  · change (1 : Operator (2^(width H n+j+2+(l+2)))).submatrix e e = 1
    ext a b : 1
    simp [Matrix.one_apply,e.injective.eq_iff]

end

variable {X : Type} {r n k : X → ℕ} {u : X → Word}
    (i : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x)))
    (tape : ∀ x, Tape (ProtocolGrid.schedule I.wire f) (n x))
    (a : ∀ x, Bits (F.width (n x))) (entry : ∀ x, Option (Bits (F.width (n x))))
    (t : X → Transcript) (c : X → Message) (pol : X → Bool) (positive : ∀ x, 1 ≤ n x)

theorem serves (blank : ∀ x, Fin (memory H (n x))) (j l : X → ℕ) (input : Fits r u)
    (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val))
    (Z : Computes r u (fun x => List.ofFn (tape x)))
    (V : Computes r u (fun x => List.ofFn (a x)))
    (E : Computes r u (fun x => record (entry x)))
    (T : History r u t) (U : Computes r u c) (O : Computes r u (fun x => [pol x]))
    (K : Computes r u (digits k)) (J' : Computes r u (digits j))
    (L' : Computes r u (digits l)) :
    Serves r u (fun x => plan hf C W H (n x) (i x) (tape x) (a x) (entry x)
      (t x) (c x) (pol x) (positive x) (blank x) (j x) (l x) (k x)) (fun _ => 6) (fun _ => record) :=
  MeasuredProgramExtend.serves (SenderCircuitUniform.sizes H input N).1 J' L'
    (SenderMemoryEndpoint.serves hf C W H i tape a entry t c pol positive blank input N J Z V E T U O K)

end
end OwfCommit.SenderMemoryExtended
