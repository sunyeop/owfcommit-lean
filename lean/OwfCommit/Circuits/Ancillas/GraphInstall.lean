import OwfCommit.Circuits.Ancillas.GraphFamily
import OwfCommit.Circuits.Ancillas.GraphReader
import OwfCommit.Circuits.Ancillas.Law
import OwfCommit.Circuits.Frontier.Device
import OwfCommit.Circuits.Participants.Prefix

/-!
# Installing the later graph moves on a single device

The packet carries its full data width. Loading it uses just the
retained prefix of the source. The same implementation works for all
measured requests, including arbitrary choices of the preceding control.
-/
namespace OwfCommit.CircuitFreshGraph

open CircuitModel (Interface Frame machine Network)
open CircuitModel.Network (gates_output read_output)
open CircuitFreshParticipant (Family)
open AdaptiveSender (fits limit_computes)
open CircuitDefer (packet selected)
open FreshAncilla (port)
open CircuitContinuation (Equivalent Report)
open FrontierCircuit (Device)
open GateStream (encode decode_size decode_encode)
open UniformWordMachine (Machine)
open SharedOpeningProgram (Hardware)
open StackProgramCompose (Outputs)
open WordAlgorithmFlush (fits_of_computes)
open ProverInstruments ClassicalInteraction

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000
set_option maxRecDepth 2600

variable (A : Family)

theorem printer :
    ∃ M : Machine, ∀ n w, Frame n w →
      Outputs M n w (encode (packet (A.operations n w))) := by
  let f := fun n w => encode (packet (A.program n w))
  have F := fits A.coefficient A.degree
  have code := A.uniform.bytes F
  obtain ⟨M,a⟩ := WordAlgorithmRelease.machine code (fits_of_computes code F)
  obtain ⟨T,b⟩ := CircuitPrefix.compile_generated 2 (limit_computes _ _) f
    ⟨M,fun n w h => a ⟨n,w,h⟩⟩
  refine ⟨T,?_⟩
  rintro n _ ⟨tag,u,len,rfl⟩
  exact b n tag u len

theorem emitted {M : Hardware} {n : ℕ} {w : Message}
    (out : Outputs M.gates n w (encode (packet (A.operations n w)))) :
    (machine M).load n (2^A.data n) w = some (port (A.operations n w)) := by
  obtain ⟨em,len⟩ := gates_output (M := M) out
  have bd : ∀ u, CircuitModel.emitted M n w = some u → u.length ≤ M.gates.fuel n := by
    intro u a
    rw [em] at a
    cases a
    exact len
  rw [← CircuitModel.call_machine M n _ w _ bd,em]
  exact FreshAncilla.call_packet (A.operations n w) _ ((decode_size (decode_encode _)).trans len)

structure Installed (B : Interface) : Prop where
  load : ∀ n w, Frame n w → B.load n (2^A.data n) w = some (port (A.operations n w))
  start : ∀ n w, Frame n w → w.take 1 = [false] → B.read n w = A.answer n w
  read : ∀ n w, Frame n w → w.take 1 = [true] → ∀ h,
    B.read n (w ++ List.ofFn h ++ [false,false]) = observed A n w h

variable {A} {I : Interface}

theorem Installed.run (H : Installed A I) (n : ℕ) (w : Message)
    (F : Frame n w) (flag : w.take 1 = [true]) (ρ : State (2^A.data n)) :
    (I.act n (2^A.data n) w).run ρ = (act A n (2^A.data n) w).run ρ := by
  rw [at_width]
  exact FreshAncilla.act_run (A.operations n w) (A.ok n w) ρ I n w (observed A n w)
    (H.load n w F) (H.read n w F flag)

theorem Installed.equivalent (H : Installed A I) (n : ℕ) (w : Message)
    (F : Frame n w) (flag : w.take 1 = [true]) :
    Equivalent (act A n (2^A.data n) w) (I.act n (2^A.data n) w) := by
  rw [at_width]
  exact FreshAncilla.deferred (A.operations n w) (A.ok n w) I n w (observed A n w)
    (H.load n w F) (H.read n w F flag)

theorem Installed.select (H : Installed A I) (n : ℕ) (w : Message)
    (F : Frame n w) (flag : w.take 1 = [true]) (test : Report → Bool)
    {r : ℕ} (σ : JointOperator (2^A.data n) r) :
    selected (I.act n (2^A.data n) w) test σ =
      selected (act A n (2^A.data n) w) test σ :=
  (CircuitContinuation.Equivalent.selected (H.equivalent n w F flag) test σ).symm

theorem hardware (A : Family) : ∃ M : Hardware, Installed A (machine M) := by
  obtain ⟨G,hg⟩ := printer A
  obtain ⟨O,start,observe⟩ := reader A
  let M : Hardware := ⟨G,O⟩
  refine ⟨M,fun n w F => emitted A (M := M) (hg n w F),
    fun n w F e => read_output (M := M) (start n w F e),?_⟩
  intro n w F flag h
  have e : (w ++ List.ofFn h).take 1 = [true] := by
    cases w with
    | nil => cases flag
    | cons x xs => exact flag
  exact read_output (M := M) (observe n _ (F.append _) e)

theorem install (A : Family) : ∃ B : Device, Installed A B.denote := by
  obtain ⟨M,H⟩ := hardware A
  exact ⟨Device.ofNetwork (Network.ofHardware M),by rw [Device.hardware]; exact H⟩

end
end OwfCommit.CircuitFreshGraph
