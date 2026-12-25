import V19ReversibleTransducer
import V19ReversibleOWF
import V19RoutineProofGrowth

/-! Coherent evaluation of a framed input with a prescribed output width. The work tape is returned blank. -/
namespace OwfCommit.V19CircuitProofXor

open SimulatorCost V19FiniteGateSet V19UniformWordMachine
open V19OpeningControlledGate (Word)
open V19ReversibleTransducerStep (width encode)
open V19ReversibleTransducerIO (inputCode)
open V19ReversibleTransducerSemantics (Snapshot)
open V19ReversibleTransducerSchedule (Network size initialBits)
open V19ReversibleOWFReadout (readout evalResult)
open V19RoutineProofGrowth
open scoped BigOperators
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19ReversibleTransducer.encoded_trace from V19ReversibleTransducer

def network (P : Program) (m cap k : ℕ) : Network (2*m) (width P cap) k :=
  ⟨V19ReversibleTransducerIO.initialize P m cap,
    V19ReversibleTransducerStep.clauses P cap, readout P cap k⟩

abbrev qubits (P : Program) (m t k : ℕ) : ℕ := size (2*m) (width P (m+t)) k t

def compile (P : Program) (m t k : ℕ) : Word (qubits P m t k) :=
  V19ReversibleTransducerSchedule.compile (network P m (m+t) k) t

def registers (P : Program) (m t k : ℕ) (input : List Bool) (output : Bits k) :
    Bits (qubits P m t k) := initialBits (inputCode m input) output

theorem decoded (P : Program) (m t k : ℕ) (input : List Bool) (fits : input.length ≤ m) :
    V19ReversibleTransducerSchedule.decodedBits (network P m (m+t) k) t
      (inputCode m input) = evalResult k (P.run t input) := by
  have trace := OwfCommit.V19ReversibleTransducer.encoded_trace P m t input fits t le_rfl
  let N := V19ReversibleTransducer.network P m (m+t)
  let s := (Snapshot.tick P)^[t] (Snapshot.start P input)
  have h : s.revOutput.length ≤ m+t := by
    have h := (Snapshot.iterate_bounds P t input).2
    exact (h.1.trans h.2).trans (by omega)
  change (fun i => V19ReversibleTransducerLogic.eval (readout P (m+t) k i)
    ((V19ReversibleTransducerSchedule.advanceBits N)^[t]
        (V19ReversibleTransducerSchedule.computed N (inputCode m input)))) = _
  rw [trace,← Snapshot.result_run]
  exact V19ReversibleOWFReadout.readout_exact P (m+t) k s h

theorem run_entry (P : Program) (m t k : ℕ) (input : List Bool) (fits : input.length ≤ m)
    (z : Bits k) (a : Bits (qubits P m t k)) :
    run (compile P m t k) (basis _ a) (basis _ (registers P m t k input z)) =
      if a = registers P m t k input (fun j => xor (z j) (evalResult k (P.run t input) j))
      then 1 else 0 := by
  unfold compile registers
  rw [V19ReversibleTransducerSchedule.compile_entry,decoded P m t k input fits]

theorem run_reference_entry (P : Program) (m t k ref : ℕ)
    (input : List Bool) (fits : input.length ≤ m) (z : Bits k) (a : Bits (qubits P m t k))
    (u v : Fin (2^ref)) :
    let q := qubits P m t k
    run (V19CHVStartupWirePadding.padWord ref (compile P m t k))
        (V19CHVStartupWirePadding.pairBasis q ref (basis q a,u))
        (V19CHVStartupWirePadding.pairBasis q ref (basis q (registers P m t k input z),v)) =
      if u = v then if a = registers P m t k input (fun j => xor (z j) (evalResult k (P.run t input) j))
        then 1 else 0 else 0 := by
  dsimp only
  rw [V19CHVStartupWirePadding.run_pad_entry,run_entry P m t k input fits]

theorem compile_length (P : Program) (m t k : ℕ) :
    let d := width P (m+t)
    (compile P m t k).length ≤ 2*(70*d+t*(70*(d*(3*(P.extraLabels+2)))))+133*k := by
  let d := width P (m+t)
  apply V19ReversibleOWFCost.compile_length (network P m (m+t) k) t d (d*(3*(P.extraLabels+2))) k
  · calc
      _ ≤ ∑ _ : Fin d, (1 : ℕ) := Finset.sum_le_sum
        (fun j _ => V19ReversibleTransducerIO.initialize_count P m (m+t) j)
      _ = d := by simp
  · calc
      _ ≤ ∑ _ : Fin d, (3*(P.extraLabels+2)) := Finset.sum_le_sum
        (fun j _ => V19ReversibleTransducerStep.clauses_count P (m+t) j)
      _ = d*(3*(P.extraLabels+2)) := by simp
  · calc
      _ ≤ ∑ _ : Fin k, (1 : ℕ) := Finset.sum_le_sum
        (fun j _ => V19ReversibleOWFReadout.readout_count P (m+t) k j)
      _ = k := by simp
  · intro j u hu
    exact (V19ReversibleTransducerIO.initialize_arity P m (m+t) j u hu).trans (by decide)
  · exact V19ReversibleTransducerStep.clause_width P (m+t)
  · exact V19ReversibleOWFReadout.readout_arity P (m+t) k

variable {X : Type} {r m t k : X → ℕ}

theorem space (P : Program) (M : Poly r m) (T : Poly r t) :
    Poly r (fun x => width P (m x+t x)) :=
  (const r (P.extraLabels+2)).add ((const r (P.extraStacks+3)).mul
    (((M.add T).add (const r 1)).mul (const r 2)))

theorem resources (P : Program) (M : Poly r m) (T : Poly r t) (K : Poly r k) :
    Poly r (fun x => qubits P (m x) (t x) (k x)) ∧
    Poly r (fun x => (compile P (m x) (t x) (k x)).length) := by
  have d := space P M T
  have step := (const r 70).mul (d.mul (const r (3*(P.extraLabels+2))))
  exact ⟨((((const r 2).mul M).add ((T.add (const r 1)).mul d)).add K).add (const r 1),
    (((const r 2).mul (((const r 70).mul d).add (T.mul step))).add ((const r 133).mul K)).mono
      fun x => compile_length P (m x) (t x) (k x)⟩

end OwfCommit.V19CircuitProofXor
