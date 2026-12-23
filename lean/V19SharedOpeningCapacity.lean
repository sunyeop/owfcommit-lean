import V19SharedOpening

/-! The reached leaf of a measured graph sender needs one record for each
measured environment basis label, and one extra blank record per arm. -/
namespace OwfCommit.V19SharedOpeningCapacity

open ArgumentReduction ClassicalInteraction ProverInstruments HamiltonianProtocol GraphInteraction
open V19SharedOpening V19NPRowRegister V19NPReachableRows ProverResponseLaw

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open private OwfCommit.V19NPResponseLeaf.liveRow from V19NPResponseLeaf

theorem wordRecords {d : ℕ} (W : Word d d) (M : V19UniformWordMachine.Machine) (n : ℕ) (query : Message) :
    InstrumentDilation.workspace (W.send M n query).instrument = 2^W.env+1 := by
  change Fintype.card (Option ((i : Fin (2^W.env)) × Fin 1)) = _
  simp [Fintype.card_option,Fintype.card_sigma,Nat.add_comm]

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}

def answerEnv (A : GraphProgram R) (P : BitProtocol) (n : ℕ) (r : Row Message) (b : Bool) : ℕ :=
  (A.answer P n r.statement r.graph r.dim r.repetition r.commitments b r.control).1.env

/-- The exact dimensions are obtained from the two actual answer words,
including the blank record and retaining all measured outcomes in each arm. -/
theorem rowWorkspace_eq (A : GraphProgram R) (P : BitProtocol) (n : ℕ) (T : Register Message) (r : T.Key) :
    V19NPLeafWidth.rowWorkspace (graphFamily R) A P n T r =
      r.val.dim * (2^(answerEnv A P n r.val false)+2^(answerEnv A P n r.val true)+3) := by
  let f := A.answer P n r.val.statement r.val.graph r.val.dim r.val.repetition r.val.commitments false r.val.control
  let t := A.answer P n r.val.statement r.val.graph r.val.dim r.val.repetition r.val.commitments true r.val.control
  change r.val.dim + (r.val.dim*InstrumentDilation.workspace (f.1.send A.observer n f.2).instrument +
    r.val.dim*InstrumentDilation.workspace (t.1.send A.observer n t.2).instrument) = _
  rw [wordRecords f.1 A.observer n f.2,wordRecords t.1 A.observer n t.2]
  change _ = r.val.dim * (2^f.1.env + 2^t.1.env + 3)
  ring

theorem rowWorkspace_le (A : GraphProgram R) (P : BitProtocol) (n : ℕ) (T : Register Message)
    (r : T.Key) (m e : ℕ) (memory : r.val.dim ≤ 2^m)
    (environment : ∀ b, answerEnv A P n r.val b ≤ e) :
    V19NPLeafWidth.rowWorkspace (graphFamily R) A P n T r ≤ 2^(m+e+3) := by
  rw [rowWorkspace_eq]
  have hf := Nat.pow_le_pow_right (by decide : 0 < 2) (environment false)
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (environment true)
  have p : 0 < (2 : ℕ)^e := Nat.pow_pos (by decide)
  calc
    _ ≤ 2^m * (8*2^e) := Nat.mul_le_mul memory (by omega)
    _ = _ := by rw [pow_add,pow_add]; ring

theorem reached_memory (D : WitnessPreservingReduction K R) (A : GraphProgram R) (P : BitProtocol)
    (n : ℕ) (r : Row Message) (h : r ∈ table (graphFamily R) D A P n graphGenerators) :
    r.dim = (graphGenerators A n).memory := by
  obtain ⟨sample,generated,j,_,t,start,stop,committed,rfl⟩ :=
    V19NPCodecBounds.original_commit (graphFamily R) D A P n graphGenerators r h
  exact V19NPEncodedProgram.generated_dimension _ _ generated

def workspace (A : GraphProgram R) (n m e : ℕ) (memory : (graphGenerators A n).memory ≤ 2^m) :
    V19NPBinarySender.Workspace (graphFamily R) graphGenerators A n :=
  ⟨m+e+3,m,memory⟩

/-- The canonical binary leaf allocation follows from a memory-width bound
and the actual two response environment widths on the reached rows. -/
theorem reachedFits (D : WitnessPreservingReduction K R) (key : V19Grid.KeyWire F) (f : FunctionFamily d)
    (A : GraphProgram R) (n m e : ℕ) (W : V19NPEncodedProgram.Widths Message)
    (memory : (graphGenerators A n).memory ≤ 2^m)
    (environment : ∀ r ∈ table (graphFamily R) D A (V19PublicTheorem.protocol key f) n graphGenerators,
      ∀ b, answerEnv A (V19PublicTheorem.protocol key f) n r b ≤ e) :
    V19NPBinarySender.ReachedFits (graphFamily R) D graphGenerators graphGenerator_polynomial key f A n W
      (workspace A n m e memory) := by
  intro r reached admitted
  apply rowWorkspace_le (r := ⟨r,admitted⟩) (m := m) (e := e)
  · change r.dim ≤ _
    rw [reached_memory D A _ n r reached]
    exact memory
  · exact environment r reached

/-- If a word came from the finite stream generator, the physical measured
environment fits its actual classical clock. -/
theorem loaded_env {M : V19UniformWordMachine.Machine} {p e n : ℕ} {query : Message}
    {W : Word (2^p) (2^p)} (h : Word.load M p e n query = some W) : W.env ≤ M.fuel n := by
  unfold Word.load at h
  cases ran : M.run n query with
  | none => simp [ran] at h
  | some out =>
    cases read : V19GateStream.decode out.output with
    | none => simp [ran,read] at h
    | some block =>
      by_cases width : block.qubits = p+e
      · simp [ran,read,width] at h
        subst W
        have count := V19GateStream.decode_size read
        have clock := M.run_bounds ran
        simp only [V19GateStream.Block.size] at count
        change e ≤ _
        omega
      · simp [ran,read,width] at h

/-- No report width certificate is needed for the malicious sender. The
receiver's independently supplied bound only fixes the common wire width. -/
def widths (A : GraphProgram R) (n receiverWidth : ℕ) : V19NPEncodedProgram.Widths Message :=
  ⟨controlCodec,max (A.observer.fuel n) receiverWidth,A.observer.fuel n⟩

theorem codecBounds (D : WitnessPreservingReduction K R) (key : V19Grid.KeyWire F) (f : FunctionFamily d)
    (A : GraphProgram R) (n receiverWidth : ℕ)
    (receiver : let P := V19PublicTheorem.protocol key f
      ∀ r t m, V19NPCodecBounds.Fits (widths A n receiverWidth).message t →
        m.length ≤ (widths A n receiverWidth).message → (P.reply n r t m).length ≤ receiverWidth) :
    V19NPEncodedProgram.Bounds (graphFamily R) D graphGenerators key f A n (widths A n receiverWidth) := by
  refine ⟨⟨graphWireBounds D A _ n _ (le_max_left ..) ?_⟩,
    ⟨graphControlBounds D A _ n _ le_rfl⟩⟩
  intro r t m fits short
  exact (receiver r t m fits short).trans (le_max_right ..)

end
end OwfCommit.V19SharedOpeningCapacity

namespace OwfCommit.V19SharedOpening

open ClassicalInteraction NativeSenderOpening SimulatorCost ArgumentReduction ProverInstruments

noncomputable section

/-- Fix one observer program for each physical code. Its finite instruction
table is reused at every security length for sends and opening observations. -/
def fixedObserverDescription {G H : GateSet} {Code : Type} (observer : Code → V19UniformWordMachine.Machine)
    (describe : BitProtocol → Code → ℕ → Opening G H) (P : BitProtocol) (code : Code) (n : ℕ) : Opening G H :=
  { describe P code n with observer := observer code, length := n }

def fixedObserverInterpreter {G H : GateSet} {Code : Type} (observer : Code → V19UniformWordMachine.Machine)
    (describe : BitProtocol → Code → ℕ → Opening G H) : Interpreter :=
  interpreter (fixedObserverDescription observer describe)

def fixedObserverRegistration {G H : GateSet} {Code : Type}
    (observer : Code → V19UniformWordMachine.Machine) (describe : BitProtocol → Code → ℕ → Opening G H)
    (P : BitProtocol) (code : Code) (n : ℕ) :
    V19GateOpening.Sender G H ((fixedObserverInterpreter observer describe).circuit P code n) :=
  registered (fixedObserverDescription observer describe) P code n

/-- The abstract interpreter interface has no program availability axiom.
In particular, an unrestricted interface cannot imply registration. -/
theorem noRegistration_empty {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
    (D : WitnessPreservingReduction K R) (U : Family R)
    (gens : U.Program → ℕ → V19NPGenerator.Generator R)
    (lengths : ∀ A, ∃ a k : ℕ, ∀ n, (gens A n).width ≤ a*(n+1)^k)
    (J : Interpreter) [IsEmpty J.Program] (key : V19Grid.KeyWire F) (f : FunctionFamily d) (G H : GateSet)
    (A : U.Program) : ¬ Nonempty (V19GateOpening.Compilation D U gens lengths J key f G H) := by
  rintro ⟨registration⟩
  exact isEmptyElim (registration.program A 0)

end
end OwfCommit.V19SharedOpening
