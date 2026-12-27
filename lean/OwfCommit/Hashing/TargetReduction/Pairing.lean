import OwfCommit.Hashing.TargetReduction.Retag
import OwfCommit.Recording.ResponseSampler.Compose
import OwfCommit.Circuits.MeasuredPrograms.Spec

/-! The two-stage terminal outcome concatenates the candidate and the measured answer only on a successful observation. Both a failed terminal outcome and a skipped terminal plan retain exactly the prescribed all-zero payload. -/
namespace OwfCommit.TargetReductionPairing

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmBit
open GateArithmeticPacket (cat)
open HonestImplementationBits (width)
open TargetReductionSchedule (Num BitCode)
open RecorderControllerCodec (cell)
open FairTapeMachine (append append_cells)
open MeasuredProgramSpec (record)
open MeasuredProgramPlan (Plan)
open ResponseSamplerData (Serves)
open ResponseSamplerCompose (transform)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

theorem record_cell {m : ℕ} (z : Option (Bits m)) :
    record z = List.ofFn (cell z) := by
  cases z <;> simp [record,cell,List.ofFn_succ]

variable {X : Type} {r a b m d k : X → ℕ} {u : X → Word}
    {x : ∀ i, Bits (a i)} {y : ∀ i, Option (Bits (b i))}

theorem read (h : Fits r u) (Y : Computes r u (fun i => record (y i))) :
    Computes r u (fun i => [(y i).isSome]) ∧
    BitCode r u (fun i => (y i).getD (fun _ => false)) :=
  TargetReductionRetag.payload (y := y) h (Y.output (fun _ => record_cell _))

theorem prepend (h : Fits r u) (A : BitCode r u x) (Y : Computes r u (fun i => record (y i))) :
    Computes r u (fun i => record ((y i).map (append (x i)))) := by
  obtain ⟨B,T⟩ := read h Y
  have U := byBit h B A (uniformBits h (width h A) false)
  apply (cat h B (cat h U T)).output
  intro i
  cases e : y i
  · simp [e,record,List.ofFn_const]
  · simp [e,record,append_cells]

theorem combine {P : ∀ i, Plan (Option (Bits (b i))) (d i) (k i)}
    (A : BitCode r u x) (H : Serves r u P m (fun _ => record)) :
    Serves r u (fun i => ResponseSamplerLocal.map (P i) (Option.map (append (x i))))
      m (fun _ => record) := by
  apply transform (fun i => Option.map (append (x i))) H
  intro Y s v p z fit Z
  exact prepend (x := fun i => x (p i)) (y := z) fit.fit (fit.get A) Z

theorem empty (h : Fits r u) (B : Num r u b) :
    Computes r u (fun i => record (none : Option (Bits (b i)))) := by
  apply (cat h (HonestImplementationCases.no h) (uniformBits h B false)).output
  intro i
  simp [record,List.ofFn_const]

theorem skip (h : Fits r u) (B : Num r u b) :
    Serves (d := d) (k := k) r u
      (fun i => ResponseSamplerLocal.constant (none : Option (Bits (b i)))) m
      (fun _ => record) :=
  ResponseSamplerCompose.fixed (v := fun i => (none : Option (Bits (b i)))) (empty h B)

end
end OwfCommit.TargetReductionPairing
