import V19NPChosenAttack
import V19NPSlotAttack
import V19UniformPublicStop

/-! The concrete collapse-binding sender for the measured generator.
The interpreter premise implements one uniform family of circuits. -/
namespace OwfCommit.V19NPNativeCompiler

open ArgumentReduction ProverInstruments ProverResponseLaw NativeSenderOpening Filter
open V19NPGenerator V19NPOpeningAttack
open scoped Classical ComplexOrder MatrixOrder

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section Compiler

variable {K : ReductionModel} {R : Relation} {base : BitProtocol}
  (D : WitnessPreservingReduction K R) (valid : PublicStop.Rule) (U : Family R)
  (gens : U.Program → ℕ → Generator R)
  (width : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C*(n+1)^k)

local notation "family" => V19NPGenerator.install U gens
local notation "P₀" => valid.protocol base
local notation "slot" => slots U gens D width
local notation "bound" => slots_pos U gens D width
local notation "ix[" A "," n "]" => beforeIndex family D A P₀ n (gens A n).finite
local notation "cap[" A "," n "]" => fun i => capacity U gens D width P₀ A n ((ix[A,n] i).property)
local notation "graphTest" => fun A n => (V19NPCompiledRound.opening D P₀ U gens width A n).val

/-- Run the unmodified graph interactions around the chosen slot, with
the external receiver supplying the selected commitment transcript. -/
def edgeCircuit (A : U.Program) (n : ℕ) (e : Fin (slot A n)) : Circuit :=
  V19NPChosenAttack.circuit valid (ix[A,n]) (slot A n) (cap[A,n]) (bound A n) (gens A n).finite e

/-- The retained report selects the concrete graph-opening preparation. -/
def finish (A : U.Program) (n : ℕ) (e : Fin (slot A n)) :
    Transcript → (edgeCircuit (base := base) D valid U gens width A n e).Control →
      Preparation (edgeCircuit (base := base) D valid U gens width A n e).memory ((graphTest) A n).test.dim :=
  V19NPChosenAttack.opening valid (ix[A,n]) (slot A n) (cap[A,n]) (bound A n) (gens A n).finite e

/-- The sender samples the public edge slot before its first external
wire call and retains that branch through the opening test. -/
def attacker (A : U.Program) (n : ℕ) : Circuit :=
  V19NPMixedOpening.installed (edgeCircuit (base := base) D valid U gens width A n)
    (V19NPSlotAttack.prior (bound A n)) ((graphTest) A n).test (finish (base := base) D valid U gens width A n)

private theorem edge_entry (A : U.Program) (n : ℕ) (e : Fin (slot A n)) (rounds : 0 < (P₀).rounds n)
    (i j : Fin ((graphTest) A n).test.dim) (different : ((graphTest) A n).test.bit i ≠ ((graphTest) A n).test.bit j) :
    let L := (graphTest) A n
    let C := edgeCircuit (base := base) D valid U gens width A n e
    preparedDensity C L.test (restrictToTranscript C L.test (finish (base := base) D valid U gens width A n e))
      P₀ n (valid.valid n) i j =
        ((V19NPGraphPreparation.atEdge L e).apply L.round.density) i j :=
  V19NPChosenAttack.entries valid (ix[A,n]) (slot A n) (cap[A,n]) (bound A n)
    (gens A n).finite e rounds i j different

/-- The fully specified sender has the graph test's signed gap at each
input size where the commitment protocol has a round. -/
theorem attacker_gap (A : U.Program) (n : ℕ) (rounds : 0 < (P₀).rounds n) :
    (NativeSenderOpening.test (attacker (base := base) D valid U gens width A n) P₀ n (valid.valid n)).signedGap P₀ n =
      ((graphTest) A n).test.signedGap P₀ n := by
  let L := (graphTest) A n
  let branches := edgeCircuit (base := base) D valid U gens width A n
  let prior := V19NPSlotAttack.prior (bound A n)
  let prepare := finish (base := base) D valid U gens width A n
  refine V19NPOffDiagonal.signedGap (V19NPMixedCommit.commitCircuit branches prior) L.test
    (V19NPMixedOpening.mixedFinish branches prior L.test prepare) P₀ n (valid.valid n) ?_
  intro i j _ _ different
  change L.test.state i j = preparedDensity _ L.test
    (V19NPMixedOpening.guardedFinish branches prior L.test prepare) P₀ n (valid.valid n) i j
  rw [V19NPMixedOpening.guardedPreparedDensity_eq _ _ _ _ _ _ _ rounds,← V19NPGraphPreparation.atEdge_average L]
  simp only [Matrix.sum_apply,Matrix.smul_apply,prior,V19NPSlotAttack.prior_apply]
  exact Finset.sum_congr rfl (fun e _ => congrArg (fun z : ℂ => ((slot A n : ℝ)⁻¹) • z)
    (edge_entry (base := base) D valid U gens width A n e rounds i j different).symm)

variable (J : Interpreter)

/-- A uniform program for the explicit sender and its opening instruments. -/
structure Implementation where
  program : U.Program → J.Program
  compiled : ∀ A, ∀ᶠ n in atTop, J.circuit P₀ (program A) n =
    attacker (base := base) D valid U gens width A n

variable {D valid U gens width J}

/-- Derive the opening comparison from the actual receiver experiment. -/
def Implementation.gates (I : Implementation (base := base) D valid U gens width J)
    (live : BitProtocol → ℕ → Transcript → Bool) (stopping : ∀ n, live P₀ n = valid.valid n)
    (rounds : ∀ n, 0 < (P₀).rounds n) :
    V19NPSlotAttack.Gates D P₀ U gens width J live where
  commit := edgeCircuit (base := base) D valid U gens width
  finish := finish (base := base) D valid U gens width
  entries A := Eventually.of_forall fun n e i j _ _ different => by
    rw [stopping n]
    exact (edge_entry (base := base) D valid U gens width A n e (rounds n) i j different).symm
  program := I.program
  compiled := I.compiled

end Compiler

section V19

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (D : WitnessPreservingReduction K R) (U : Family R) (gens : U.Program → ℕ → Generator R)
  (width : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C*(n+1)^k)
  (J : Interpreter) (key : V19Grid.KeyWire F) (f : FunctionFamily d)

local notation "baseWire" => V19StoppedSecurity.padded key f
local notation "stopRule" => V19Abort.rule key f
local notation "P₀" => V19PublicTheorem.protocol key f

private theorem rounds_pos (n : ℕ) : 0 < (P₀).rounds n := by
  let C := (V19Grid.schedule key f).copies
  change 0 < (if C.normal n then C.count n * C.span n else 1)
  split
  · exact Nat.mul_pos (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)) (Nat.zero_lt_succ _)
  · decide

/-- Uniform implementation of the concrete v19 sender. -/
abbrev ImplementationV19 := Implementation (base := baseWire) D stopRule U gens width J

/-- The v19 public-stop rule and positive wire length fix the remaining
inputs to the soundness proof. -/
def v19Gates (I : ImplementationV19 D U gens width J key f) :
    V19NPSlotAttack.Gates D P₀ U gens width J (V19UniformPublicStop.live key f) :=
  I.gates _ (V19UniformPublicStop.stopping key f _) (rounds_pos key f)

/-- The single assembled sender used by the v19 soundness theorem. -/
def v19Attack (I : ImplementationV19 D U gens width J key f) :
    V19NPOffDiagonal.Gates D P₀ U gens width J (V19UniformPublicStop.live key f) :=
  (v19Gates D U gens width J key f I).assemble (rounds_pos key f)

end V19

end
end OwfCommit.V19NPNativeCompiler
