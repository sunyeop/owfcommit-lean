import V19NPRowRegister
import V19NPLeafBlocks
import V19NPResponseLeaf
import V19NPSlotFinish
import V19NPStreamReduction

/-! Wire the row-dependent opening channels to one common output register.
The chosen block is addressed by the slot and the observed classical row.
The conditional quantum state is supplied only when the operation runs. -/
namespace OwfCommit.V19NPRegisteredOpening
open Matrix ClassicalInteraction ArgumentReduction ProverInstruments ProverResponseLaw GraphInteraction
open HamiltonianProtocol NativeSenderOpening V19NPOpeningAttack V19NPReachableRows V19NPRowRegister
open V19NPStreamGraphScore V19NPLocalScoreSum
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open private OwfCommit.V19NPResponseLeaf.fixed_transcript OwfCommit.V19NPResponseLeaf.liveRow
  OwfCommit.V19NPResponseLeaf.edgeAt from V19NPResponseLeaf
open private OwfCommit.V19NPLocalScoreSum.score_zero from V19NPLocalScoreSum

variable {R : Relation} (U : Family R) (A : U.Program) (P : BitProtocol) (n : ℕ)
  (T : Register (U.Control A n)) {m : ℕ}

def leaf (q : Fin m × T.Key) : OpeningTest :=
  let r := q.2.val
  V19NPResponseLeaf.liveLabels U A P n r.statement r.graph r.repetition r.commitments
    (T.dim_pos r q.2.property) r.control q.1

def shared (m : ℕ) := V19NPLeafBlocks.test (leaf (m := m) U A P n T)

local notation "S" => shared U A P n T m

/-- An unregistered classical row rejects. Every registered row uses
the isometric inclusion of its actual Kraus preparation in that block. -/
def terminal (s : Fin m) : V19NPStreamDensity.Final (U.Control A n) (S).dim := fun x G j rows c d =>
  let r : Row (U.Control A n) := ⟨x,G,j,rows,c,d⟩
  letI := T.check r
  if h : T.admits r then
    V19NPLeafBlocks.placed (leaf U A P n T) (s,⟨r,h⟩)
      (V19NPResponseLeaf.livePreparation U A P n x G j rows (T.dim_pos r h) c s)
  else V19NPAdaptiveFinish.reject d (S).dim

theorem guarded_score (s : Fin m) (b : Bool) (x : Message) (G : GraphInstance)
    (j : ℕ) (rows : Commitments G.vertices) {d : ℕ} (c : U.Control A n) (ρ : State d)
    (allowed : T.admits ⟨x,G,j,rows,c,d⟩) (edge : Edge G.vertices)
    (hit : (edgeOrder G.vertices)[s.val]? = some edge) :
    scoreOn S P n b ((V19NPStreamDensity.guardKernel S s.val (terminal U A P n T s)
      x G j rows c d).apply ρ.density) =
      OpeningMixture.score (V19NPResponseLeaf.liveTest U A P n x G j rows (T.dim_pos _ allowed) c s ρ) P n b := by
  let r : Row (U.Control A n) := ⟨x,G,j,rows,c,d⟩
  let key : Fin m × T.Key := (s,⟨r,allowed⟩)
  let prep := V19NPResponseLeaf.livePreparation U A P n x G j rows (T.dim_pos _ allowed) c s
  have fixed (a : Fin (leaf U A P n T key).dim) : (leaf U A P n T key).transcript a = rows edge := by
    have atRow := OwfCommit.V19NPResponseLeaf.fixed_transcript
      (OwfCommit.V19NPResponseLeaf.liveRow U A P n x G j rows (T.dim_pos r allowed) c) s a
    change _ = ((edgeOrder G.vertices)[s.val]?.map rows).getD [] at atRow
    change (V19NPResponseLeaf.labels (OwfCommit.V19NPResponseLeaf.liveRow U A P n x G j rows (T.dim_pos r allowed) c) s).transcript a = rows edge
    simpa only [hit,Option.map_some,Option.getD_some] using atRow
  simp only [V19NPStreamDensity.guardKernel,hit,terminal,dite_eq_left allowed]
  have h := V19NPLeafBlocks.score_guarded (leaf U A P n T) key prep P n b ρ.density
    (rows edge) (rows edge) fixed
  rw [ite_eq_left rfl] at h
  refine h.trans ?_
  exact V19NPLocalOpening.openingTest_score
    (V19NPResponseLeaf.liveTest U A P n x G j rows (T.dim_pos r allowed) c s ρ) P n b

section Soundness
variable {K : ReductionModel} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (D : WitnessPreservingReduction K R) (gens : U.Program → ℕ → V19NPGenerator.Generator R)
  (width : ∀ A, ∃ c k : ℕ, ∀ n, (gens A n).width ≤ c * (n+1)^k)
  (key : V19Grid.KeyWire F) (f : FunctionFamily d)
local notation "wire" => V19PublicTheorem.protocol key f
local notation "rule" => V19Abort.rule key f
local notation "family" => V19NPGenerator.install U gens
local notation "count" => V19NPGenerator.slots U gens D width A n
local notation "labels" => shared family A wire n T count
local notation "lastOp" => terminal (m := count) family A wire n T
local notation "finishOp" => V19NPSlotFinish.controller U A wire n labels lastOp

/-- A single native sender, including the measured quantum prefix, external
commitment and common opening register. -/
def circuit : Circuit :=
  V19NPStreamMixture.guardedCircuit U D A wire n gens width labels finishOp

open private OwfCommit.V19NPNativeCompiler.rounds_pos from V19NPNativeCompiler

/-- Coverage refers only to classical output data of the prover. -/
def Covers : Prop := ∀ r ∈ table U D A wire n gens, T.admits r

theorem gap_eq (covers : Covers U A n T D gens key f) :
    (test (circuit U A n T D gens width key f) wire n (V19UniformPublicStop.live key f wire n)).signedGap wire n =
      V19NPStreamReduction.expectedGap D U gens width key f A n := by
  let rounds := OwfCommit.V19NPNativeCompiler.rounds_pos key f n
  rw [V19UniformPublicStop.stopping,circuit,V19NPStreamGap.uniform labels wire n U D A gens width rule finishOp rounds,
    V19NPStreamReduction.expectedGap]
  apply congrArg ((count : ℝ)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro s _
  rw [V19NPSlotFinish.score U D A wire n gens rule labels lastOp s rounds]
  apply scoreMean_congr
  rintro (_ | p) reached
  · rw [gap_eq_sub]
    simp only [V19NPStreamDensity.value,V19NPStreamReduction.measuredScore,scoreOn,
      OwfCommit.V19NPLocalScoreSum.score_zero,sub_self]
  cases p with
  | «live» x G j t mem =>
    obtain ⟨d,c,σ⟩ := mem
    obtain ⟨e,hit⟩ := edge_live U D A wire n gens rule rounds s.val x G j t c σ reached
    have allowed := covers _ (mem_live U D A wire n gens rule rounds s.val x G j t c σ reached)
    rw [gap_eq_sub]
    exact congrArg₂ (· - ·) (guarded_score family A wire n T s false x G j t c σ allowed e hit)
      (guarded_score family A wire n T s true x G j t c σ allowed e hit)
  | _ =>
    rw [gap_eq_sub]
    simp only [V19NPStreamDensity.value,V19NPStreamReduction.measuredScore,scoreOn,
      OwfCommit.V19NPLocalScoreSum.score_zero,sub_self]

/-- The source distribution itself provides a finite classical register
that covers every live path. Its enumeration does not carry a time bound. -/
def finiteCircuit : Circuit := circuit U A n (reachable U D A wire n gens) D gens width key f

theorem finiteCircuit_gap :
    (test (finiteCircuit U A n D gens width key f) wire n (V19UniformPublicStop.live key f wire n)).signedGap wire n =
      V19NPStreamReduction.expectedGap D U gens width key f A n := by
  apply gap_eq
  intro r membership
  exact membership

end Soundness
end
end OwfCommit.V19NPRegisteredOpening
