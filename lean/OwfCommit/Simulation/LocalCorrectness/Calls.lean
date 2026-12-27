import OwfCommit.Arguments.Verifiers.InputSizedVerifier
import OwfCommit.Simulation.LocalCorrectness.Local
import OwfCommit.Simulation.LocalCorrectness.Projection
import OwfCommit.Simulation.LocalCorrectness.Execution

/-! Discharge the local part of the simulator certificate for input-sized
verifiers. The remaining test refers only to the chosen physical word.
It can be proved by inspecting its occupied initialized rows. -/
namespace OwfCommit.LocalSimulation
open ClassicalInteraction GuessCircuitCost Matrix VerifiedSimulation VerifierSimulation
open AdaptivePath MatchedKrausError KrausEquality RewindCircuit
open scoped Classical ENNReal Matrix.Norms.L2Operator

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
attribute [local irreducible] Tree.Close Tree.padded Tree.selectedReplacement
  AdaptiveVerifierTree.matchedTree InputSizedVerifier.compactTree
open private OwfCommit.RewindCircuit.Circuit.forward_adjoint_mul from OwfCommit.Simulation.RewindCircuit

section Criterion
variable {N : NativePrograms} (trees : N.Verifier → (J : Round) → Tree Bool J.d)
  (G : MeasuredSimulator.Generated N)

/-- Native products versus the physical successful branch, with precisely
the original uniformity and error quantifiers. -/
def SelectedAccuracy : Prop :=
  ∀ (A : N.Verifier) (c k : ℕ), ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧
    Negligible (fun n => ENNReal.ofReal (e n)) ∧
    ∀ (n : ℕ) (X : TrueInput), X.vertices ≤ c*(n+1)^k → ∀ i : Fin (SequentialSoundness.logSquaredRounds n),
      let J : Round := ⟨n,X.vertices,X.graph,X.privateDim,i⟩
      let T := trees A J
      let C := (G.program A J).circuit (G.valid A J)
      ∃ addr : T.Path ↪ Fin C.finish.rank,
        ‖columns (Tree.padded addr (T.selected true)) - columns (matchedKraus C)‖ ≤ e n

theorem byCalls_iff_of_local (allLocal : ∀ A J, LocalIsometries (trees A J)) :
    AdaptiveRoundCompilation.ByCalls trees G ↔ SelectedAccuracy trees G := by
  constructor
  · intro impl A c k
    obtain ⟨e,pos,small,all⟩ := impl A c k
    refine ⟨e,pos,small,?_⟩
    intro n X size i
    let J : Round := ⟨n,X.vertices,X.graph,X.privateDim,i⟩
    let C := (G.program A J).circuit (G.valid A J)
    obtain ⟨addr,R,a,localFit,total⟩ := all n X size i
    exact ⟨addr,(Tree.compiled_error (T := trees A J) R C addr a _ localFit le_rfl).trans total⟩
  · intro impl A c k
    obtain ⟨e,pos,small,all⟩ := impl A c k
    refine ⟨e,pos,small,?_⟩
    intro n X size i
    let J : Round := ⟨n,X.vertices,X.graph,X.privateDim,i⟩
    obtain ⟨addr,total⟩ := all n X size i
    refine ⟨addr,nativeCalls (trees A J),0,native_close (allLocal A J),?_⟩
    rw [native_selected,zero_add]
    exact total

end Criterion

section Physical
variable {d : ℕ} (T : Tree Bool d) (L : AdaptivePathDilation.Layout T)
    (W : PhysicalWorkspace.Program d) (fit : L.bits + 1 = W.bits) (h : W.Preserves)

def taggedAddress : T.Path ↪ Fin (2 ^ W.bits) :=
  (AdaptivePathDilation.pathAddress T L).trans
    (finCongr (congrArg (fun n => 2 ^ n) fit)).toEmbedding

/-- Only the occupied rows of the actual initialized circuit enter this
comparison. The ideal product specifies the required private action. -/
def pathOverlap : Operator d :=
  ∑ p : T.Path, (T.product p)ᴴ * slot (W.circuit h).forward (taggedAddress T L W fit p)

def PhysicalRows : Prop :=
  ∀ (p : T.Path) (i j : Fin d),
    SimulatorCost.run W.forward (Fin.castLE W.capacity (finProdFinEquiv (i,taggedAddress T L W fit p)))
      (Fin.castLE W.capacity (finProdFinEquiv (j,(W.circuit h).zero))) = T.product p i j

theorem physical_slots (rows : PhysicalRows T L W fit h) (p : T.Path) :
    slot (W.circuit h).forward (taggedAddress T L W fit p) = T.product p := by
  ext i j : 1
  exact (forward_entry W h _ j).trans (rows p i j)

theorem overlap_selected (localIso : LocalIsometries T) {ε : ℝ} (pos : 0 ≤ ε)
    (close : ‖1 - pathOverlap T L W fit h‖ ≤ ε^2/2) :
    ∃ addr : T.Path ↪ Fin (W.circuit h).finish.rank,
      ‖columns (Tree.padded addr (T.selected true)) - columns (matchedKraus (W.circuit h))‖ ≤ ε := by
  obtain ⟨addr,bound⟩ := projection_bound T L W fit h
  refine ⟨addr,bound.trans ?_⟩
  rw [idealColumns_padded]
  exact occupied_bound (taggedAddress T L W fit) T.product (W.circuit h).forward
    (product_complete localIso) (OwfCommit.RewindCircuit.Circuit.forward_adjoint_mul _) pos close

theorem pathOverlap_exact (localIso : LocalIsometries T)
    (rows : ∀ p, slot (W.circuit h).forward (taggedAddress T L W fit p) = T.product p) :
    pathOverlap T L W fit h = 1 := by
  unfold pathOverlap
  simp_rw [rows]
  exact product_complete localIso

/-- Local prefix execution of the actual finite word is sufficient for
the full forward comparison. No transfer on arbitrary ancilla inputs is needed. -/
def ExecutesLayout : Prop :=
  Executes T W.forward (W.E * (W.circuit h).Z)
    (fun p => outputSector W.E (taggedAddress T L W fit p))

theorem execution_exact (ran : ExecutesLayout T L W fit h) :
    SimulatorCost.run W.forward * (W.E * (W.circuit h).Z) = W.E * idealColumns T L W fit := by
  rw [idealColumns_padded]
  exact executes_columns T W.forward _ W.E (taggedAddress T L W fit) ran

theorem execution_selected (ran : ExecutesLayout T L W fit h) :
    ∃ addr : T.Path ↪ Fin (W.circuit h).finish.rank,
      columns (Tree.padded addr (T.selected true)) = columns (matchedKraus (W.circuit h)) := by
  obtain ⟨addr,bound⟩ := physical_bound T L W fit h
  rw [execution_exact T L W fit h ran,sub_self,norm_zero] at bound
  exact ⟨addr,sub_eq_zero.mp (norm_le_zero_iff.mp bound)⟩
end Physical

section Compact
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : PublicHashKey.Index F) (f : FunctionFamily d)
local notation "wire" => (InputSizedVerifier.compactPrograms I f).toWire
  (TrafficCalendar.codec I.wire f) (TrafficArgument.incoming I f)
local notation "nativeTree" => InputSizedVerifier.compactTree I f
theorem input_local (A : (wire).Verifier) (J : Round) :
    LocalIsometries (nativeTree A J) := by
  unfold InputSizedVerifier.compactTree InputSizedVerifier.matchedTree
  exact matchedTree_local _ _ _

attribute [local irreducible] InputSizedVerifier.compactPrograms
variable (G : MeasuredSimulator.Generated
  ((InputSizedVerifier.compactPrograms I f).toWire
    (TrafficCalendar.codec I.wire f) (TrafficArgument.incoming I f)))

/-- No local error witness or replacement implementation is needed. -/
theorem byCalls_iff :
    AdaptiveRoundCompilation.ByCalls (N := (wire)) (nativeTree) G ↔ SelectedAccuracy (N := (wire)) (nativeTree) G :=
  byCalls_iff_of_local (N := (wire)) (nativeTree) G (input_local I f)

/-- A concrete sufficient test at exponentially small accuracy. In
particular it does not call for checking individual unused labels. -/
theorem byCalls_of_overlap
    (overlap : ∀ (A : (wire).Verifier) (J : Round),
      ∃ (L : AdaptivePathDilation.Layout (nativeTree A J)) (fit : L.bits + 1 = (G.program A J).bits),
        ‖1 - pathOverlap (nativeTree A J) L (G.program A J) fit (G.valid A J)‖ ≤
          ((1/2 : ℝ)^J.n)^2/2) :
    AdaptiveRoundCompilation.ByCalls (N := (wire)) (nativeTree) G := by
  apply (byCalls_iff I f G).mpr
  intro A c k
  refine ⟨fun n => (1/2 : ℝ)^n,fun n => by positivity,
    SequentialSoundness.half_pow_negligible_linear (rounds := id) (Filter.Eventually.of_forall fun _ => le_rfl),?_⟩
  intro n X _ i
  let J : Round := ⟨n,X.vertices,X.graph,X.privateDim,i⟩
  obtain ⟨L,fit,gap⟩ := overlap A J
  exact overlap_selected _ L (G.program A J) fit (G.valid A J) (input_local I f A J)
    (by positivity : 0 ≤ (1/2 : ℝ)^J.n) gap

theorem byCalls_of_rows
    (rows : ∀ (A : (wire).Verifier) (J : Round),
      ∃ (L : AdaptivePathDilation.Layout (nativeTree A J)) (fit : L.bits + 1 = (G.program A J).bits),
        ∀ p, slot ((G.program A J).circuit (G.valid A J)).forward
            (taggedAddress (nativeTree A J) L (G.program A J) fit p) = (nativeTree A J).product p) :
    AdaptiveRoundCompilation.ByCalls (N := (wire)) (nativeTree) G := by
  apply byCalls_of_overlap I f G
  intro A J
  obtain ⟨L,fit,correct⟩ := rows A J
  refine ⟨L,fit,?_⟩
  rw [pathOverlap_exact _ L (G.program A J) fit (G.valid A J) (input_local I f A J) correct,
    sub_self,norm_zero]
  positivity

/-- A basis test on the generated finite word. Neither a dense ideal
unitary nor an equality for every possible auxiliary input is required. -/
theorem byCalls_of_physical_rows
    (rows : ∀ (A : (wire).Verifier) (J : Round),
      ∃ (L : AdaptivePathDilation.Layout (nativeTree A J)) (fit : L.bits + 1 = (G.program A J).bits),
        PhysicalRows (nativeTree A J) L (G.program A J) fit (G.valid A J)) :
    AdaptiveRoundCompilation.ByCalls (N := (wire)) (nativeTree) G := by
  apply byCalls_of_rows I f G
  intro A J
  obtain ⟨L,fit,correct⟩ := rows A J
  exact ⟨L,fit,physical_slots _ L (G.program A J) fit (G.valid A J) correct⟩

/-- Prefix checks for actual emitted gate lists produce the original
certificate with zero error, uniformly in the graph and private dimension. -/
theorem byCalls_of_execution
    (ran : ∀ (A : (wire).Verifier) (J : Round),
      ∃ (L : AdaptivePathDilation.Layout (nativeTree A J)) (fit : L.bits + 1 = (G.program A J).bits),
        ExecutesLayout (nativeTree A J) L (G.program A J) fit (G.valid A J)) :
    AdaptiveRoundCompilation.ByCalls (N := (wire)) (nativeTree) G := by
  apply (byCalls_iff I f G).mpr
  intro A c k
  refine ⟨fun _ => 0,fun _ => le_rfl,?_,?_⟩
  · intro j
    simp only [ENNReal.ofReal_zero,mul_zero]
    exact tendsto_const_nhds
  · intro n X _ i
    let J : Round := ⟨n,X.vertices,X.graph,X.privateDim,i⟩
    obtain ⟨L,fit,correct⟩ := ran A J
    obtain ⟨addr,eq⟩ := execution_selected _ L (G.program A J) fit (G.valid A J) correct
    refine ⟨addr,?_⟩
    rw [eq,sub_self,norm_zero]

end Compact
end
end OwfCommit.LocalSimulation
