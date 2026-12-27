import OwfCommit.Circuits.Adaptive.SenderFamily
import OwfCommit.Circuits.Adaptive.Prover
import OwfCommit.Circuits.Participants.Prefix

/-!
# Adaptive continuations of false-instance generators

The finite controller receives a bounded prefix of each request.
Observation appends the original measurement history. A single pair of
TM0 programs handles all graph sizes, edges and classical control states.
The retained data starts in the state supplied by the generator.
-/
namespace OwfCommit.CircuitAdaptiveGraph

open CircuitModel (Interface Frame machine Network Strategy family)
open CircuitModel.Network (gates_output)
open AdaptiveSender (Family Input fits limit_computes)
open CircuitDefer (action packet port)
open CircuitContinuation (idle)
open GateStream (encode decode_size decode_encode)
open UniformWordMachine (Machine)
open SharedOpeningProgram (Hardware Query)
open SharedOpening (decodeReport)
open StackProgramCompose (Outputs)
open WordAlgorithmFlush (fits_of_computes)
open FrontierCircuit (Device)
open CircuitAdaptiveSource (Source)
open ArgumentReduction RelationExecution ProverInstruments

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 820000
set_option maxRecDepth 2700

variable (A : Family)

def observed (n : ℕ) (w : Message) (h : Bits (A.records n (A.atInput n w).w)) :=
  A.answer n (w ++ List.ofFn h)

def measured (n : ℕ) (w : Message) :=
  action (A.operations n w) (A.ok n w) (decodeReport ∘ observed A n w)

def act (n d : ℕ) (w : Message) : Action Message d :=
  if e : 2^A.data n = d then e ▸ measured A n w else idle d

theorem at_width (n : ℕ) (w : Message) : act A n (2^A.data n) w = measured A n w := by
  rw [act,dite_eq_left rfl]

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
  exact CircuitDefer.call_packet _ _ ((decode_size (decode_encode _)).trans len)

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
  exact CircuitDefer.act_run (A.operations n w) (A.ok n w) ρ I n w (observed A n w)
    (H.load n w F) (H.read n w F flag)

variable {R : Relation}

structure Prover (R : Relation) where
  source : Source
  falseOnly : source.FalseOnly R
  later : Family
  memory : ∀ n, source.data n = later.data n

namespace Prover
variable (B : Prover R)

def strategy : Strategy R where
  generate n := (B.source.generate B.falseOnly n).law
  start n x G := B.later.answer n (Query.start n ⟨x,G,0,fun _ => [],[],0⟩).encode
  moves _ n x G d := {
    send j e earlier t c := act B.later n d (Query.send n ⟨x,G,j,earlier,c,d⟩ e t).encode
    answer j t b c := act B.later n d (Query.answer n ⟨x,G,j,t,c,d⟩ b).encode }

theorem dimension (n : ℕ) (z : FalseSample R) (hz : z ∈ (B.strategy.generate n).support) :
    z.prover.dim = 2^B.later.data n := by
  have h : (z.statement,z.prover) ∈ (B.source.joint n).support := by
    rw [← B.source.generate_joint B.falseOnly n,PMF.mem_support_map_iff]
    exact ⟨z,hz,rfl⟩
  obtain ⟨i,_,_,eq⟩ := (B.source.joint_support n _ _).mp h
  rw [← eq,← B.memory n]
  rfl

end Prover

def runs (R : Relation) : FalseRuns R :=
  (family (Prover.strategy (R := R))).machines.falseRuns WireSoundness.verifier

end
end OwfCommit.CircuitAdaptiveGraph
