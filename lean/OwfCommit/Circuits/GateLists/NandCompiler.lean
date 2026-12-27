import OwfCommit.Circuits.Simulation.Meter
import OwfCommit.Circuits.Participants.GraphAgree

/-! # Compilation of arbitrary size-uniform NAND graph controllers -/
namespace OwfCommit.CircuitModel.Network

open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits plus number)
open WordAlgorithmPair (pack)
open UniformWordMachine (Machine)
open StackProgramCompose (Outputs)
open SharedOpeningProgram (Query Hardware guarded)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 2300

/-- Recover the public parameter from the actual message and then read
a bounded prefix. The suffix need not satisfy any global length bound. -/
theorem framed {limit : ℕ → ℕ} (generate : Computes id (digits id) (digits limit))
    (f : ℕ → Message → Message)
    (code : ClassicalMap f)
    (agree : ∀ n w, f n (w.take (limit n)) = f n w) :
    ∃ M : Machine, ∀ n w, Frame n w → Outputs M n w (f n w) := by
  have size : Poly id limit := WordAlgorithmJoin.size
    (WordAlgorithmJoin.fit.mpr (self _)) generate
  obtain ⟨M,hM⟩ := CircuitPrefix.compile_generated 2 generate f (code.bounded size)
  refine ⟨M,fun i v input => ?_⟩
  obtain ⟨t,y,two,rfl⟩ := input
  rw [← agree i (t ++ pack i y)]
  exact hM i t y two

variable (B : Network)

def gatePacket (n : ℕ) (w : Message) : Message :=
  packet (B.gates.limit n) w (B.gates.value n w)

theorem gate_code :
    ∃ M : Machine, ∀ n w, Frame n w → Outputs M n w (B.gatePacket n w) := by
  have unary : Fits (id : ℕ → ℕ) (digits id) := WordAlgorithmJoin.fit.mpr (self _)
  apply framed (plus unary B.gates.limit_uniform (number unary 1)) B.gatePacket
  · intro Y r n u w F N W
    exact packet_computes F (B.gates.limit_computes F N) W (B.gates.value_computes F N W)
  · intro n w
    have e := B.gates.run_agree n (w := w.take (B.gates.limit n+1)) (v := w)
      (by rw [List.take_take,min_eq_left (Nat.le_succ _)])
    simp only [gatePacket,packet,CircuitBoolean.Clock.value,e,List.take_take,
      min_eq_left (by omega : 1 ≤ B.gates.limit n + 1)]

theorem reader_code :
    ∃ M : Machine, ∀ n w, Frame n w → Outputs M n w (B.denote.read n w) :=
  framed B.reader.limit_uniform B.denote.read B.read_map B.read_take

/-- The observer guard consumes a step before executing the compiled
program. Its adjusted clock still gives the full required time. -/
theorem read_output {M : Hardware} {n : ℕ} {w v : Message}
    (out : Outputs M.observer n w v) : (machine M).read n w = v := by
  obtain ⟨a,h,rfl⟩ := out
  have enough : M.observer.fuel n ≤ (guarded M.observer).fuel n - 1 := by
    simp only [guarded,Machine.fuel,Nat.add_mul,one_mul]
    have hp : 1 ≤ (n+1)^M.observer.degree := Nat.one_le_pow _ _ (by omega)
    omega
  rw [machine_read,M.observer.program.run_more_fuel h enough]
  rfl

theorem gates_output {M : Hardware} {n : ℕ} {w v : Message}
    (out : Outputs M.gates n w v) :
    emitted M n w = some v ∧ v.length ≤ M.gates.fuel n := by
  obtain ⟨a,h,rfl⟩ := out
  have s := M.gates.run_bounds h
  exact ⟨by rw [emitted,h]; rfl,s.1.trans s.2⟩

open private OwfCommit.CircuitModel.Network.emitted_bound from OwfCommit.Circuits.Uniform.Network

theorem compile_graph : ∃ M : Hardware, Agrees B.denote (machine M) := by
  obtain ⟨G,hg⟩ := B.gate_code
  obtain ⟨R,hr⟩ := B.reader_code
  let M : Hardware := ⟨G,R⟩
  refine ⟨M,funext (fun n => ?_),?_,fun n w f => (read_output (M := M) (hr n w f)).symm⟩
  · let w := (Query.source n).encode
    obtain ⟨em,len⟩ := gates_output (M := M) (hg n w (Frame.source n))
    change boot (B.gates.limit n) (B.output n w) = _
    rw [← boot_machine M n _ (OwfCommit.CircuitModel.Network.emitted_bound M n _),em]
    exact boot_packet _ _ w (by simp [w,Query.encode]) _ len
  · intro n d w f flag
    obtain ⟨em,len⟩ := gates_output (M := M) (hg n w f)
    change call (B.gates.limit n) d (B.output n w) = _
    rw [← call_machine M n d w _ (OwfCommit.CircuitModel.Network.emitted_bound M n w),em]
    exact call_packet _ _ _ w flag _ len

end
end OwfCommit.CircuitModel.Network
