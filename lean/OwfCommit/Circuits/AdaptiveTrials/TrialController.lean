import OwfCommit.Circuits.AdaptiveTrials.TrialStage
import OwfCommit.Circuits.MeasuredPrograms.Input
import OwfCommit.Recording.ResponseSampler.Data
import OwfCommit.Opening.SenderCircuit.Observer

/-! Compile a serving procedure by distinguishing active and terminal
histories. Only the former need a gate list. At the terminal length the
same controller returns a verdict and a padded output string. -/
namespace OwfCommit.AdaptiveTrialController

open StackProgramCode (Word)
open StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmSlice (take drop)
open WordAlgorithmPredicate (natLt branch)
open UniformWordMachine (Machine)
open GateArithmeticPacket (cat)
open VerifierInputLoad (gatesOf)
open CoherentSimulationShape (bank)
open CoherentSimulationAligned (request)
open CoherentSimulationReport (payload payload_list)
open CoherentSimulationMachine (emitRequest)
open MeasuredProgramPlan (Plan detect)
open MeasuredProgramInput
open ResponseSamplerData (Access Slots Serves)
open AdaptiveTrialStage (Controls)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false

variable {Y : Type} (A : Config Y) {X : Y → Type} {q : Y → ℕ}
    (P : ∀ i, Plan (X i) (2^(A.p i)) (A.k i))
    (test : ∀ i, X i → Bool) (code : ∀ i, X i → Bits (q i))

def data (a : Y) (h : List (Bits (A.k a))) : Bits (bank (setup A a)) :=
  RoundSchedulePlan.pad (bank (setup A a)) (code a ((P a).output h))

def response (z : View A) : Word :=
  if z.hist.length < (B z).t then
    List.ofFn (request (B z) (gatesOf ((P z.J).word z.hist)))
  else List.ofFn (payload (B z) (test z.J ((P z.J).output z.hist)) (data A P code z.J z.hist))

theorem ready (M : Machine) (ok : ∀ z : View A, Outputs M
    (MeasuredProgramInput.r z) (MeasuredProgramInput.u z) (response A P test code z))
    (a : Y) : Controls (setup A a) M (fun _ => detect (P a) (test a)) (data A P code a) := by
  constructor
  · intro x h lt
    let z : View A := ⟨a,x,h,[],by rw [List.append_nil]; exact lt.le⟩
    have eq := ok z
    rw [response,ite_eq_left (show z.hist.length < (B z).t from lt)] at eq
    simp only [MeasuredProgramInput.u,tape,z,List.append_nil] at eq
    exact eq
  · intro x h lt y
    let z : View A := ⟨a,x,h,[y],by rw [List.length_append,List.length_singleton]; exact lt⟩
    have eq := ok z
    rw [response,ite_eq_left (show z.hist.length < (B z).t from lt)] at eq
    exact eq
  · intro x h done
    let z : View A := ⟨a,x,h,[],by rw [List.append_nil]; exact done.le⟩
    have eq := ok z
    rw [response,ite_eq_right (show ¬ z.hist.length < (B z).t from Nat.not_lt.mpr done.ge)] at eq
    simp only [MeasuredProgramInput.u,tape,z,List.append_nil,done] at eq
    exact eq

theorem compute (L : Computes A.size A.arg (digits A.p))
    (K : Computes A.size A.arg (digits A.k)) (T : Computes A.size A.arg (digits A.t))
    (C : Computes A.size A.arg (digits A.c))
    (S : Serves A.size A.arg P A.t (fun i y => test i y :: List.ofFn (code i y))) :
    Computes (@MeasuredProgramInput.r _ A) MeasuredProgramInput.u (response A P test code) := by
  have D : Access A.size A.arg (@MeasuredProgramInput.r _ A) MeasuredProgramInput.u View.J :=
    ⟨fits A,scale A,(field A).1⟩
  obtain ⟨_,bytes,len⟩ := contents (A := A) (D.get T) (D.get C) (D.get K)
  have H : Slots (@MeasuredProgramInput.r _ A) MeasuredProgramInput.u View.hist := ⟨bytes,len⟩
  apply branch D.fit (natLt D.fit len (D.get T))
  · let a := fun i : {z : View A // z.hist.length < A.t z.J} => i.val
    have E := D.restrict a
    have cmd := S.command _ _ E (H.restrict a) (fun i => i.property)
    apply (emitRequest (fun i => B (a i)) E.fit (E.get L) (E.get K) cmd).output
    intro i
    rw [response,ite_eq_left (show (a i).hist.length < (B (a i)).t from i.property)]
  · let a := fun i : {z : View A // ¬ z.hist.length < A.t z.J} => i.val
    have E := D.restrict a
    have out := S.output _ _ E (H.restrict a)
      (fun i => Nat.le_antisymm (valid (a i)) (Nat.le_of_not_gt i.property))
    have N := number E.fit 1
    have bankSize := GateStreamCodeLayer.extent E.fit (plus E.fit (E.get L) (E.get K)) (E.get K)
    have bits := SenderCircuitObserver.resize
      (fun i => code (a i).J ((P (a i).J).output (a i).hist)) E.fit bankSize (drop E.fit out N)
    apply (cat E.fit (take E.fit out N) bits).output
    intro i
    rw [response,ite_eq_right (show ¬ (a i).hist.length < (B (a i)).t from i.property),payload_list]
    rfl

end
end OwfCommit.AdaptiveTrialController
