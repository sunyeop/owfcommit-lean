import OwfCommit.Circuits.Printing.Traffic

/-!
# The original verifier, the fixed circuit and their entire record

There is no externally imposed bound on the finite verifier. The same
replacement works for every round, every observer and every joint input,
and hence for the complete execution on a witness-bearing statement.
-/
namespace OwfCommit.PrintedCircuit.Static.Verifier

open ArgumentReduction RelationExecution ClassicalInteraction OutputChannel
open HamiltonianProtocol GuessCircuitCost VerifiedSimulation
open CircuitModel (SameChannel)
open SharedOpeningProgram (Hardware)
open TranscriptBridge (Event logFor fullViews fullReal Update real sourceReal lifted
  attach observed_real)
open TranscriptBuffer (relabel)
open UniformDirectedCompiler (Compiler)
open CompiledViews (withReference)
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000
set_option maxRecDepth 3400

variable {V : Verifier} {M : Hardware} {P : BitProtocol} (H : V.Sessions P M)

local notation "A" => CircuitContinuation.programs
local notation "B" => InputSizedVerifier.native

include H in
theorem Sessions.silent (J : Round) (C : Cycle J.h) :
    SameChannel
      (SampledHonest.realRound A V.port P J.n J.h J.graph C J.d J.i)
      (SampledHonest.realRound B M P J.n J.h J.graph C J.d J.i) := by
  intro r ρ
  by_cases h : IsCycle C ∧ Contains J.graph C
  · let δ : Update 1 := fun _ => id
    let σ := attach (0 : Fin 1) ρ
    have eq := H J C δ σ
    have a := (observed_real A V.port J.d δ P J.n J.h J.graph C J.i h.1 h.2 σ).1
    have b := (observed_real B M J.d δ P J.n J.h J.graph C J.i h.1 h.2 σ).1
    have back : TranscriptBridge.forget σ = ρ := TranscriptBridge.forget_attach _ _
    rw [back] at a b
    exact a.symm.trans ((congrArg (fun x : JointOperator (J.d*1) r => TranscriptBridge.forget (m := 1) x) eq).trans b)
  · simp only [SampledHonest.realRound,dite_eq_right h]

include H in
theorem Sessions.repeated (n h : ℕ) (G : Graph h) (C : Cycle h) (d : ℕ) :
    SameChannel (real A V.port P n h G C d) (real B M P n h G C d) :=
  SameChannel.sequence _ _ fun i => H.silent ⟨n,h,G,d,i⟩ C

variable {R : Relation} (D : Compiler R)
local notation "D₀" => D.toBinary.toReduction

include H in
theorem Sessions.rounds (n h : ℕ) (G : Graph h) (C : Cycle h) (d : ℕ)
    {m : ℕ} (δ : Update m) :
    SameChannel
      (real (TranscriptBridge.programs A) (TranscriptBridge.observed A V.port d δ) P n h G C (d*m))
      (real (TranscriptBridge.programs B) (TranscriptBridge.observed B M d δ) P n h G C (d*m)) :=
  SameChannel.sequence _ _ fun i => H ⟨n,h,G,d,i⟩ C δ

include H in
theorem Sessions.monitor (n : ℕ) (X : TrueSample R) {k : ℕ} (δ : Update k) (a : Fin k) :
    sourceReal D₀ A V.port P n X δ a = sourceReal D₀ B M P n X δ a := by
  have e (Y : VerifierSimulation.TrueInput) :
      TranscriptBridge.output A V.port P n Y δ a =
        TranscriptBridge.output B M P n Y δ a :=
    H.rounds n Y.vertices Y.graph Y.witness Y.privateDim δ
      (TranscriptBridge.attach a Y.initial)
  unfold sourceReal
  rw [e (lifted D₀ A V.port n X)]
  rfl

def nativeActual (P : BitProtocol) (N : Hardware) (n : ℕ) (X : TrueSample R) {m : ℕ}
    (g : List Event → Fin m) :=
  let f := (logFor B N P n D₀ X).decode
  let v := fullViews B N P n D₀ X
  (withReference (relabel X.privateDim (g ∘ f)) X.referenceDim).apply (v.state false)

include H in
theorem Sessions.actual_eq (n : ℕ) (X : TrueSample R) {m : ℕ} (g : List Event → Fin m) :
    actual D V P n X g = nativeActual D P M n X g := by
  dsimp only [actual,nativeActual]
  rw [TranscriptBridge.full_real]
  let T := logFor A V.port P n D₀ X
  refine TranscriptCircuit.Replay.labels D₀ B M P n X _ T.decode
    (fullReal A V.port P n D₀ X) ?_ g
  intro k δ a
  rw [← H.monitor D]
  exact TranscriptBridge.replay A V.port P n D₀ X k δ a

end
end OwfCommit.PrintedCircuit.Static.Verifier
