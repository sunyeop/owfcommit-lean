import OwfCommit.Simulation.Implementation.SimulatorDilation
import OwfCommit.Hashing.UniformTargetTheorem

/-! A gate backend on the canonical tape register. Primitive synthesis
certifies slots and the two exact phase operators. The initialized word
and its matched native output follow from those local certificates. -/
namespace OwfCommit.SZKSimulatorBackend

open ClassicalInteraction HamiltonianProtocol Matrix VerifiedSimulation GuessCircuitCost
open SimulatorCost SZKSimulatorDilation
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open private OwfCommit.InstrumentComposition.pathIndex from OwfCommit.Quantum.InstrumentComposition
open private OwfCommit.SZKSimulatorDilation.mixIndex from OwfCommit.Simulation.Implementation.SimulatorDilation
open private OwfCommit.RewindCircuit.initialize_adjoint_mul OwfCommit.RewindCircuit.projector_selfadjoint
  OwfCommit.RewindCircuit.projector_mul_self from OwfCommit.Simulation.RewindCircuit

private theorem phase_unitary {w : ℕ} (Q : Operator w) (adjoint : Qᴴ = Q) (square : Q * Q = Q) :
    (1 + (Complex.I - 1) • Q) ∈ unitaryGroup (Fin w) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  let a : ℂ := Complex.I - 1
  have zero : a + star a + star a * a = 0 := by
    simp only [a,Complex.star_def,map_sub,Complex.conj_I,map_one]
    calc
      _ = -(Complex.I * Complex.I) - 1 := by ring
      _ = 0 := by rw [Complex.I_mul_I]; ring
  change (1 + a • Q) * (1 + a • Q)ᴴ = 1
  calc
    _ = 1 + (a + star a + star a * a) • Q := by
      simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_one,Matrix.conjTranspose_smul,adjoint,
        Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.smul_mul,
        smul_add,smul_smul,square,add_smul]
      abel
    _ = 1 := by rw [zero,zero_smul,add_zero]

def matchGate {d : ℕ} (L : Layout d) : unitaryGroup (Fin (d * L.workspace)) ℂ :=
  ⟨L.matchAction, phase_unitary L.projector
    (OwfCommit.RewindCircuit.projector_selfadjoint L.matchFlag)
    (OwfCommit.RewindCircuit.projector_mul_self L.matchFlag)⟩

def blankGate {d : ℕ} (L : Layout d) : unitaryGroup (Fin (d * L.workspace)) ℂ :=
  ⟨L.blankAction, phase_unitary (L.zeroInput * L.zeroInputᴴ)
    (by rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]) (by
      have iso : L.zeroInputᴴ * L.zeroInput = 1 :=
        OwfCommit.RewindCircuit.initialize_adjoint_mul d L.zero
      rw [Matrix.mul_assoc,← Matrix.mul_assoc L.zeroInputᴴ,iso,Matrix.one_mul])⟩

private theorem interpret_append {O : Type} {w : ℕ} (denote : O → Operator w) (l m : List O) :
    interpret denote (l ++ m) = interpret denote m * interpret denote l := by
  induction l with
  | nil => simp [interpret]
  | cons a l ih => simp [interpret,ih,Matrix.mul_assoc]

private theorem interpret_map {O T : Type} {w : ℕ} (denote : O → Operator w) (f : T → O) (l : List T) :
    interpret denote (l.map f) = interpret (denote ∘ f) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [interpret,ih]

private theorem interpret_ones {O : Type} {w : ℕ} (denote : O → Operator w) (l : List O)
    (one : ∀ a ∈ l, denote a = 1) : interpret denote l = 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [interpret,one a (List.mem_cons_self),Matrix.mul_one]
    exact ih (fun b hb => one b (List.mem_cons_of_mem a hb))

private theorem interpret_stages {O : Type} {d w : ℕ} (denote : O → Operator w) (l : List O)
    (stage : ℕ → RewindCircuit.Rect d w)
    (advance : ∀ i : Fin l.length, denote (l.get i) * stage i.val = stage (i.val+1)) :
    interpret denote l * stage 0 = stage l.length := by
  induction l generalizing stage with
  | nil => simp [interpret]
  | cons a l ih =>
    have first : denote a * stage 0 = stage 1 := advance ⟨0,Nat.zero_lt_succ _⟩
    have later (i : Fin l.length) : denote (l.get i) * stage (i.val+1) = stage ((i.val+1)+1) :=
      advance i.succ
    rw [interpret,Matrix.mul_assoc,first]
    exact ih (fun i => stage (i+1)) later

private theorem mixIndex_onto {D O : Type} [Fintype D] [Fintype O] {d : ℕ}
    (μ : PMF D) (next : D → Instrument O d) (o : O) (j : Fin ((InstrumentComposition.mix μ next).rank o)) :
    ∃ a, ∃ k : Fin ((next a).rank o), OwfCommit.SZKSimulatorDilation.mixIndex μ next o a k = j := by
  obtain ⟨⟨a,rank,k⟩,rfl⟩ := (OwfCommit.InstrumentComposition.pathIndex (InstrumentComposition.sample μ d) next o).surjective j
  change Fin 1 at rank
  have zero : rank = 0 := Subsingleton.elim _ _
  subst rank
  exact ⟨a,k,rfl⟩

section Round

variable {A : NativePrograms} {P : BitProtocol} {G : GateSet} (V : A.Verifier) (J : Round)

local notation "L" => (layout (P := P) V J)
local notation "I₀" => (tapeInstrument (P := P) V J)
local notation "Tape" => Bits (J.n * PermutationTapeMachine.width J.h)
local notation "W" => (J.d * InstrumentDilation.workspace I₀)
local notation "ops" => (forward P J.n J.h)

theorem recordIndex_onto (o : Bool) (k : Fin ((I₀).rank o)) :
    ∃ (g : Bool) (t : Tape) (rank : Fin ((conditioned (P := P) V J g t).rank o)),
      recordIndex (P := P) V J o g t rank = k := by
  let inner g := InstrumentComposition.mix (PMF.uniformOfFintype Tape) (conditioned (P := P) V J g)
  obtain ⟨guess,r,rfl⟩ := mixIndex_onto (PMF.uniformOfFintype Bool) inner o k
  obtain ⟨tape,rank,rfl⟩ := mixIndex_onto (PMF.uniformOfFintype Tape) (conditioned (P := P) V J guess) o r
  exact ⟨guess,tape,rank,rfl⟩

attribute [local irreducible] tapeInstrument conditioned

/-- The slot certificates carry only initialized columns. The final
columns can be checked on blank and native Kraus records. -/
structure ForwardStages (words : ForwardOp P J.n J.h → List (Step G W)) where
  stage : ℕ → RewindCircuit.Rect J.d W
  start : stage 0 = InstrumentDilation.zeroEmbedding J.d (InstrumentDilation.blank I₀)
  advance : ∀ i : Fin (ops).length, run (words ((ops).get i)) * stage i.val = stage (i.val+1)
  blank : ∀ a b : Fin J.d, stage (ops).length (InstrumentDilation.coordinate I₀ (a,none)) b = 0
  record : ∀ (o g : Bool) (t : Tape) (k : Fin ((conditioned (P := P) V J g t).rank o)) (a b : Fin J.d),
    stage (ops).length (InstrumentDilation.coordinate I₀ (a,some ⟨o,recordIndex (P := P) V J o g t k⟩)) b =
      (tapeAmplitude J g t • (conditioned (P := P) V J g t).kraus o k) a b

theorem ForwardStages.finished {words : ForwardOp P J.n J.h → List (Step G W)}
    (S : ForwardStages V J words) : S.stage (ops).length = InstrumentDilation.embed I₀ := by
  ext row col : 1
  obtain ⟨⟨a,record⟩,rfl⟩ := (InstrumentDilation.coordinate I₀).surjective row
  rw [InstrumentDilation.embed_coordinate]
  rcases record with _ | ⟨o,k⟩
  · exact S.blank a col
  · obtain ⟨guess,tape,rank,rfl⟩ := recordIndex_onto (P := P) V J o k
    exact (S.record o guess tape rank a col).trans
      (congrFun (congrFun (tape_kraus (P := P) V J o guess tape rank).symm a) col)

theorem ForwardStages.initialized {words : ForwardOp P J.n J.h → List (Step G W)}
    (S : ForwardStages V J words) :
    interpret (fun op => run (words op)) ops * InstrumentDilation.zeroEmbedding J.d (InstrumentDilation.blank I₀) =
      InstrumentDilation.embed I₀ := by
  rw [← S.start,interpret_stages _ _ _ S.advance,S.finished]

end Round

section Phases

variable {G : GateSet} {P : BitProtocol} {d n h : ℕ} (L : Layout d)
local notation "W" => (d * L.workspace)
local notation "Slots" => (ForwardOp P n h ⊕ PhaseOp (Nat.clog 2 L.workspace))

/-- Compile the two canonical phases as full gate blocks. The extra
comparison slots are empty because the blank phase block does the
entire blank-register test. -/
def primitiveWord (words : ForwardOp P n h → List (Step G W))
    (matchPhase blankPhase : List (Step G W)) : Slots → List (Step G W)
  | .inl op => words op
  | .inr .phaseMatch => matchPhase
  | .inr .phaseBlank => blankPhase
  | .inr (.testBlank _ _) => []

theorem phase_match (words : ForwardOp P n h → List (Step G W))
    (matchPhase blankPhase : List (Step G W)) (denotes : run matchPhase = (matchGate L).val) :
    interpret (run ∘ primitiveWord L words matchPhase blankPhase) [Sum.inr .phaseMatch] = L.matchAction := by
  change (1 : Operator W) * run matchPhase = L.matchAction
  rw [Matrix.one_mul,denotes]
  rfl

theorem phase_blank (words : ForwardOp P n h → List (Step G W))
    (matchPhase blankPhase : List (Step G W)) (denotes : run blankPhase = (blankGate L).val) :
    interpret (run ∘ primitiveWord L words matchPhase blankPhase)
      ((zeroPhase (Nat.clog 2 L.workspace)).map Sum.inr) = L.blankAction := by
  let act := run ∘ primitiveWord L words matchPhase blankPhase
  let bits := List.finRange (Nat.clog 2 L.workspace)
  have tests (l : List (Fin (Nat.clog 2 L.workspace))) (undo : Bool) :
      interpret act ((l.map fun i => PhaseOp.testBlank i undo).map Sum.inr) = 1 := by
    rw [interpret_map,interpret_map]
    exact interpret_ones _ _ (fun _ _ => rfl)
  change interpret act (((bits.map fun i => PhaseOp.testBlank i false) ++ [PhaseOp.phaseBlank] ++
    bits.reverse.map (fun i => PhaseOp.testBlank i true)).map Sum.inr) = _
  simp only [List.map_append,interpret_append,tests]
  change run blankPhase = L.blankAction at denotes
  simpa [act,interpret,primitiveWord] using denotes

end Phases

/-- Gate words and their primitive cost certificates on the canonical
record layout. Match and blank synthesis target fixed unitary matrices. -/
structure PrimitiveSynthesis (A : NativePrograms) (G : GateSet) (P : BitProtocol) where
  protocol : ProtocolPolynomial P
  allocation : ∀ (_ : A.Verifier) (J : Round), ForwardOp P J.n J.h → ℕ
  allocation_bound : ∀ V, ∃ c k : ℕ, ∀ J op, allocation V J op ≤ c * J.size ^ k
  workspace_bound : ∀ V J, Nat.clog 2 (layout (P := P) V J).workspace ≤ resourceSize P J (allocation V J)
  forwardCode : ∀ (V : A.Verifier) (J : Round), ForwardOp P J.n J.h →
    List (Step G (J.d * (layout (P := P) V J).workspace))
  stages : ∀ V J, ForwardStages V J (forwardCode V J)
  matchPhase : ∀ (V : A.Verifier) (J : Round), List (Step G (J.d * (layout (P := P) V J).workspace))
  blankPhase : ∀ (V : A.Verifier) (J : Round), List (Step G (J.d * (layout (P := P) V J).workspace))
  matchDenotes : ∀ V J, run (matchPhase V J) = (matchGate (layout (P := P) V J)).val
  blankDenotes : ∀ V J, run (blankPhase V J) = (blankGate (layout (P := P) V J)).val
  generate : ∀ (V : A.Verifier) (J : Round), Primitive P J (layout (P := P) V J).workspace → ℕ
  primitive_bound : ∀ V, ∃ c k : ℕ, ∀ J op,
    (primitiveWord (layout (P := P) V J) (forwardCode V J) (matchPhase V J) (blankPhase V J) op).length + generate V J op ≤
      c * resourceSize P J (allocation V J) ^ k
  other : A.Verifier → Round → ℕ
  other_bound : ∀ V, ∃ c k : ℕ, ∀ J, other V J ≤ c * resourceSize P J (allocation V J) ^ k

namespace PrimitiveSynthesis

variable {A : NativePrograms} {G : GateSet} {P : BitProtocol} (S : PrimitiveSynthesis A G P)

def gates (V : A.Verifier) (J : Round) :=
  primitiveWord (layout (P := P) V J) (S.forwardCode V J) (S.matchPhase V J) (S.blankPhase V J)

def action (V : A.Verifier) (J : Round) := run ∘ S.gates V J

/-- The ordinary backend assembled from local synthesis. Its matching
and both phase semantics are consequences of the supplied gate words. -/
def backend : GuessCircuitCost.Backend A G P where
  protocol := S.protocol
  allocation := S.allocation
  allocation_bound := S.allocation_bound
  layout := layout (P := P)
  workspace_bound := S.workspace_bound
  gates := S.gates
  action := S.action
  denotes _ _ _ := rfl
  generate := S.generate
  primitive_bound := S.primitive_bound
  other := S.other
  other_bound := S.other_bound
  matched_semantics := SZKSimulatorDilation.matched_semantics S.action (fun V J => by
    rw [interpret_map]
    exact ForwardStages.initialized V J (S.stages V J))
  match_semantics V J := phase_match (layout (P := P) V J) (S.forwardCode V J) _ _ (S.matchDenotes V J)
  zero_semantics V J := phase_blank (layout (P := P) V J) (S.forwardCode V J) _ _ (S.blankDenotes V J)

end PrimitiveSynthesis

section Paper

open PublicHashKey NativeSenderOpening NativeCHVCompiler
open ArgumentReduction ArgumentTheorem VerifiedSimulation

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {M : ComputationModel d} (J : Interpreter) (C : ℕ+) (cfg : CHVDiscreteCut.Parameters)
  (reflectionFor : ∀ u : J.Program, Reflection (I := I) (f := f) J u)
  (quantitative : ∀ (u : J.Program) (sign : Bool) (k a : ℕ),
    CHVPhysicalTarget.Estimate J u sign k a C (reflectionFor u) cfg)
  (hf : IsPostQuantumOWF M f) {efficient : BitProtocol → Prop}
  (estimates : FiniteGateCompiler.Estimates) (honest : efficient (PublicTheorem.protocol I.wire f))
  (width : HonestArgumentCost.Polynomial F.input)
  (hash : NativePreparedCommitment.InterpreterTarget (I := I) (f := f) (M := M) J reflectionFor (2*C))
  (synth : UniformTargetTheorem.Synthesis (M := M) J C cfg reflectionFor quantitative)

local notation "sem" => (NativePreparedCommitment.semantics (I := I) (f := f) J efficient)
local notation "protocol" => (PublicTheorem.protocol I.wire f)

include hf estimates honest width hash synth in
theorem argument {R} (front : DirectedHamiltonian.BinaryCompiler R)
    (index : HonestArgumentCost.Polynomial I.length) (cost : HonestArgumentCost.LocalCosts protocol)
    (U : ProverInstruments.Family R)
    (sound : NativeResponseSectors.AttackImplementation front.toReduction U (sem).execution protocol)
    (N : NativePrograms) {G : GateSet} (sim : PrimitiveSynthesis N G protocol) :
    CertifiedArgument.Conclusion front.toReduction U (sem).execution
      (HonestArgumentCost.clocks front.toReduction cost) protocol N sim.backend.faithfulDilation
      (SourceSimulator.registerClock front.toReduction sim.backend.clock).time :=
  UniformTargetTheorem.argument J C cfg reflectionFor quantitative hf estimates honest width hash synth
    front index cost U sound N sim.backend

end Paper
end
end OwfCommit.SZKSimulatorBackend
