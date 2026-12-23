import V19NPResidualInstrument
import V19NPRegisteredOpening
import V19NPLeafReadout

/-! Explicit failure channels for the streamed opening, including the
final public transcript guard and aborts of the measured suffix. -/
namespace OwfCommit.V19NPStreamFailure

open Matrix ClassicalInteraction NativeSenderOpening ProverInstruments
open HamiltonianProtocol ArgumentReduction ProverResponseLaw PrefixExecution
open V19NPOpeningAttack V19NPAdaptiveFinish V19NPResidualInstrument
open scoped Classical ComplexOrder MatrixOrder
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option maxRecDepth 1600

open private OwfCommit.V19NPOpeningAttack.Preparation.select
  OwfCommit.V19NPOpeningAttack.Preparation.select_star from V19NPOpeningAttack
open private OwfCommit.V19NPAdaptiveFinish.coords OwfCommit.V19NPAdaptiveFinish.productKraus
  OwfCommit.V19NPAdaptiveFinish.total_gram from V19NPAdaptiveFinish
open private OwfCommit.V19NPResponseLeaf.liveRow from V19NPResponseLeaf

variable {d e w : ℕ}

/-- Retain the row of the old failure register as an environment label
and write a fixed zero coordinate in the visible reject register. -/
private def discardRow (M : Matrix (Fin w) (Fin d) ℂ) (a : Fin w) : Operator d :=
  fun i j => if i.val = 0 then M a j else 0

private theorem discardRow_gram (M : Matrix (Fin w) (Fin d) ℂ) :
    ∑ a, (discardRow M a)ᴴ * discardRow M a = Mᴴ * M := by
  ext i j : 1
  rw [Matrix.sum_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  let z : Fin d := ⟨0, Nat.zero_le i.val |>.trans_lt i.isLt⟩
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
  · simp [discardRow,Matrix.conjTranspose_apply,z]
  · intro k _ hk
    have notzero : k.val ≠ 0 := fun h => hk (Fin.ext h)
    simp [discardRow,Matrix.conjTranspose_apply,notzero]

variable {K : Preparation d e}

private def resetKraus (F : Failure K) (a : Fin F.rank × Fin F.workspace) : Operator d :=
  discardRow (F.kraus a.1) a.2

/-- Discarding the failure workspace keeps the installer's original
output dimension. No live output rows are involved. -/
def resetFailure (F : Failure K) : Failure K where
  workspace := d
  rank := Fintype.card (Fin F.rank × Fin F.workspace)
  kraus a := resetKraus F ((Fintype.equivFin _).symm a)
  gram := by
    rw [(Fintype.equivFin (Fin F.rank × Fin F.workspace)).symm.sum_comp
      (fun a => (resetKraus F a)ᴴ * resetKraus F a),Fintype.sum_prod_type]
    simp only [resetKraus,discardRow_gram,F.gram]

def abort (d e : ℕ) : Failure (reject d e) where
  workspace := d
  rank := 1
  kraus _ := 1
  gram := by simp [reject]

def placeFailure {ι : Type} [Fintype ι] (leaf : ι → OpeningTest) (i : ι)
    {K : Preparation d (leaf i).dim} (F : Failure K) :
    Failure (V19NPLeafBlocks.placed leaf i K) where
  workspace := F.workspace
  rank := F.rank
  kraus := F.kraus
  gram := by
    have each (k : Fin K.rank) :
        (V19NPLeafBlocks.insertion leaf i * K.kraus k)ᴴ *
          (V19NPLeafBlocks.insertion leaf i * K.kraus k) = (K.kraus k)ᴴ * K.kraus k := by
      calc
        _ = (K.kraus k)ᴴ * ((V19NPLeafBlocks.insertion leaf i)ᴴ *
            V19NPLeafBlocks.insertion leaf i) * K.kraus k := by
          simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
        _ = _ := by rw [V19NPLeafBlocks.insertion_gram,Matrix.mul_one]
    simpa only [V19NPLeafBlocks.placed,each] using F.gram

private theorem select_square (keep : Fin e → Prop) [DecidablePred keep] :
    OwfCommit.V19NPOpeningAttack.Preparation.select keep *
      OwfCommit.V19NPOpeningAttack.Preparation.select keep =
        OwfCommit.V19NPOpeningAttack.Preparation.select keep := by
  rw [OwfCommit.V19NPOpeningAttack.Preparation.select,Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : keep i <;> simp [h]

private def dropped (K : Preparation d e) (keep : Fin e → Prop) [DecidablePred keep]
    (i : Fin K.rank) : Matrix (Fin e) (Fin d) ℂ :=
  (1 - OwfCommit.V19NPOpeningAttack.Preparation.select keep) * K.kraus i

private theorem guard_gram (K : Preparation d e) (keep : Fin e → Prop) [DecidablePred keep]
    (i : Fin K.rank) :
    (K.kraus i)ᴴ * K.kraus i =
      ((K.restrict keep).kraus i)ᴴ * (K.restrict keep).kraus i + (dropped K keep i)ᴴ * dropped K keep i := by
  let M := OwfCommit.V19NPOpeningAttack.Preparation.select keep
  let A := K.kraus i
  have star : Mᴴ = M := OwfCommit.V19NPOpeningAttack.Preparation.select_star keep
  have square : M * M = M := select_square keep
  have coStar : (1 - M)ᴴ = 1 - M := by rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,star]
  have coSquare : (1 - M) * (1 - M) = 1 - M := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,square,sub_self,sub_zero]
  change Aᴴ * A = (M * A)ᴴ * (M * A) + ((1 - M) * A)ᴴ * ((1 - M) * A)
  calc
    _ = Aᴴ * M * A + Aᴴ * (1 - M) * A := by
      rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul]; abel
    _ = (Aᴴ * (Mᴴ * M) * A) + (Aᴴ * ((1 - M)ᴴ * (1 - M)) * A) := by
      rw [star,square,coStar,coSquare]
    _ = _ := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

private def guardRejected (F : Failure K) (keep : Fin e → Prop) [DecidablePred keep] :
    Fin (resetFailure F).rank ⊕ (Fin K.rank × Fin e) → Operator d
  | .inl a => (resetFailure F).kraus a
  | .inr (a,b) => discardRow (dropped K keep a) b

/-- The guard's rejected part of each formerly live outcome becomes a
new failure map. Previously failed outcomes keep their rejection. -/
def guardFailure (F : Failure K) (keep : Fin e → Prop) [DecidablePred keep] :
    Failure (K.restrict keep) where
  workspace := d
  rank := Fintype.card (Fin (resetFailure F).rank ⊕ (Fin K.rank × Fin e))
  kraus a := guardRejected F keep ((Fintype.equivFin _).symm a)
  gram := by
    rw [(Fintype.equivFin _).symm.sum_comp (fun a => (guardRejected F keep a)ᴴ * guardRejected F keep a),
      Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp only [guardRejected,discardRow_gram,(resetFailure F).gram]
    let old : Operator d := ∑ a : Fin K.rank, (K.kraus a)ᴴ * K.kraus a
    let kept : Operator d := ∑ a : Fin K.rank, ((K.restrict keep).kraus a)ᴴ * (K.restrict keep).kraus a
    let lost : Operator d := ∑ a : Fin K.rank, (dropped K keep a)ᴴ * dropped K keep a
    have split : old = kept + lost := by
      unfold old kept lost
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun a _ => guard_gram K keep a)
    change 1 - old + lost = 1 - kept
    rw [split,sub_add_eq_sub_sub,sub_add_cancel]

section Suffix

variable {X : Type} [Fintype X] (I : Instrument X d) (next : X → Option (Preparation d e))
  (failed : ∀ a, Failure (chosen (next a)))

private abbrev RejectPaths := Σ a : X, Fin (I.rank a) × Fin (resetFailure (failed a)).rank

private def suffixReject (a : RejectPaths I next failed) : Operator d :=
  (resetFailure (failed a.1)).kraus a.2.2 * I.kraus a.1 a.2.1

private theorem suffix_gram :
    ∑ a : RejectPaths I next failed, (suffixReject I next failed a)ᴴ * suffixReject I next failed a =
      ∑ a : X, ∑ i : Fin (I.rank a), (I.kraus a i)ᴴ *
        (1 - ∑ j, ((chosen (next a)).kraus j)ᴴ * (chosen (next a)).kraus j) * I.kraus a i := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  let G := resetFailure (failed a)
  have each :
      ∑ j : Fin G.rank, (suffixReject I next failed ⟨a,i,j⟩)ᴴ * suffixReject I next failed ⟨a,i,j⟩ =
        (I.kraus a i)ᴴ * (∑ j, (G.kraus j)ᴴ * G.kraus j) * I.kraus a i := by
    simp only [G,suffixReject,Matrix.conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
  rw [each,G.gram]

/-- Compose with the actual measured instrument. Both the public
outcome and hidden Kraus index precede the selected failure map. -/
def afterFailure : Failure (afterInstrument I next) where
  workspace := d
  rank := Fintype.card (RejectPaths I next failed)
  kraus a := suffixReject I next failed ((Fintype.equivFin _).symm a)
  gram := by
    rw [(Fintype.equivFin (RejectPaths I next failed)).symm.sum_comp
      (fun a => (suffixReject I next failed a)ᴴ * suffixReject I next failed a),suffix_gram]
    change _ = 1 - ∑ a, (OwfCommit.V19NPAdaptiveFinish.productKraus I next
      (OwfCommit.V19NPAdaptiveFinish.coords I next a))ᴴ *
        OwfCommit.V19NPAdaptiveFinish.productKraus I next (OwfCommit.V19NPAdaptiveFinish.coords I next a)
    rw [(OwfCommit.V19NPAdaptiveFinish.coords I next).sum_comp
      (fun x => (OwfCommit.V19NPAdaptiveFinish.productKraus I next x)ᴴ *
        OwfCommit.V19NPAdaptiveFinish.productKraus I next x),
      OwfCommit.V19NPAdaptiveFinish.total_gram]
    simp only [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Finset.sum_sub_distrib,I.complete]

end Suffix

open V19HeavyParentInstrument

def composeFailure {X : Type} (Q : Program (Option X) d) (next : X → Preparation d e)
    (failed : ∀ a, Failure (next a)) : Failure (V19NPStreamTerminal.compose Q next) :=
  afterFailure Q.instrument (fun a => (Q.report a).map next) (fun a => by
    cases h : Q.report a with
    | none => exact abort d e
    | some x => exact failed x)

section Install

open private OwfCommit.V19NPOpeningAttack.rebase from V19NPOpeningAttack

variable (C : Circuit) (S : OpeningTest)
  (finish : Transcript → C.Control → Preparation C.memory S.dim)
  (failed : ∀ t c, Failure (finish t c))
  (P : BitProtocol) (n : ℕ) (live : Transcript → Bool)

def installFailure : Circuit :=
  { install C S finish with prepare := fun t c => (resetFailure (failed t c)).channel }

local notation "C₊" => installFailure C S finish failed

private def rebaseFailure (p : Position C P n) : Position C₊ P n :=
  ⟨p.tape,p.transcript,p.control,p.state⟩

private theorem step_failure (j : ℕ) (p : Position C P n) :
    ((process C P n live).step j p).map (Option.map (rebaseFailure C S finish failed P n)) =
      (process C₊ P n live).step j (rebaseFailure C S finish failed P n p) := by
  unfold process
  rw [PMF.map_comp]
  apply congrArg (fun f => PMF.map f ((C.send j p.transcript p.control).run p.state))
  funext out
  rcases out with _ | ⟨m,c,ρ⟩
  · rfl
  · by_cases good : live (p.transcript ++ [(m,P.reply n p.tape p.transcript m)]) = true <;>
      simp [Function.comp_apply,reply,rebaseFailure,exchange,good]

private theorem run_failure (j : ℕ) :
    (process C₊ P n live).run j =
      ((process C P n live).run j).map (Option.map (rebaseFailure C S finish failed P n)) := by
  induction j with
  | zero =>
    simp only [Process.run,process,PMF.map_comp]
    rfl
  | succ j ih =>
    rw [Process.run,Process.run,PMF.map_bind,ih,PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext p
    rcases p with _ | p
    · simp [Process.advance,PMF.pure_map]
    · exact (step_failure C S finish failed P n live j p).symm

/-- Installing the explicit failure paths preserves both full opening
scores, with the same external wire and all its original aborts. -/
theorem installed_score (measureBit : Bool) :
    OpeningMixture.score (NativeSenderOpening.test C₊ P n live) P n measureBit =
      OpeningMixture.score (NativeSenderOpening.test (install C S finish) P n live) P n measureBit := by
  let μ := run C P n live
  let e := index C P n live
  let changed := Option.map (rebaseFailure C S finish failed P n)
  let original := Option.map (OwfCommit.V19NPOpeningAttack.rebase C S finish P n)
  rw [NativeSenderOpening.score_test,NativeSenderOpening.score_test]
  change V19MarkedMass.mean (run C₊ P n live) (index C₊ P n live)
      (fun p => OpeningMixture.score (endTest C₊ P n p) P n measureBit) =
    V19MarkedMass.mean (run (install C S finish) P n live) (index (install C S finish) P n live)
      (fun p => OpeningMixture.score (endTest (install C S finish) P n p) P n measureBit)
  rw [V19MarkedMass.mean_map μ e changed (run_failure C S finish failed P n live (P.rounds n)),
    V19MarkedMass.mean_map μ e original (run_install C S finish P n live (P.rounds n))]
  apply congrArg (V19MarkedMass.mean μ e)
  funext p
  rcases p with _ | p
  · rfl
  · change channelScore S P n p.transcript measureBit
        (resetFailure (failed p.transcript p.control)).channel p.state.density =
      channelScore S P n p.transcript measureBit (finish p.transcript p.control).channel p.state.density
    exact (resetFailure (failed p.transcript p.control)).score_eq P n p.transcript measureBit p.state.density

end Install

section Registered

variable {R : Relation} (U : Family R) (A : U.Program) (P : BitProtocol) (n : ℕ)
  (T : V19NPRowRegister.Register (U.Control A n)) {m : ℕ}

local notation "shared" => V19NPRegisteredOpening.shared U A P n T m

/-- Registered leaves use their measured failure outcomes. An unregistered
classical row uses the wholly rejecting preparation. -/
def terminalFailure (s : Fin m) (x : Message) (G : GraphInstance) (j : ℕ)
    (rows : Commitments G.vertices) (c : U.Control A n) (dim : ℕ) :
    Failure (V19NPRegisteredOpening.terminal U A P n T s x G j rows c dim) := by
  by_cases allowed : T.admits ⟨x,G,j,rows,c,dim⟩
  · simp only [V19NPRegisteredOpening.terminal,dite_eq_left allowed]
    exact placeFailure (V19NPRegisteredOpening.leaf U A P n T) (s,⟨_,allowed⟩)
      (leafFailure (OwfCommit.V19NPResponseLeaf.liveRow U A P n x G j rows
        (T.dim_pos _ allowed) c) s)
  · simp only [V19NPRegisteredOpening.terminal,dite_eq_right allowed]
    exact abort dim (shared).dim

variable {S : OpeningTest} (last : Fin m → V19NPStreamDensity.Final (U.Control A n) S.dim)
  (failed : ∀ s x G j rows c dim, Failure (last s x G j rows c dim))

def controllerFailure {dim : ℕ} (t : Transcript) (o : Option (V19NPStreamSource.Frame (U.Control A n))) :
    Failure (@V19NPSlotFinish.controller R U A P n m S last dim t o) := by
  cases o with
  | none => exact abort dim S.dim
  | some frame =>
    by_cases slot : V19NPStreamMixture.selectedSlot frame < m
    · simp only [V19NPSlotFinish.controller,Option.elim_some,dite_eq_left slot,V19NPStreamDensity.finish]
      exact composeFailure (V19NPStreamWire.suffix U A P n frame t)
        (fun (rows,c) => last ⟨_,slot⟩ frame.statement frame.graph frame.repetition rows c dim)
        (fun (rows,c) => failed ⟨_,slot⟩ frame.statement frame.graph frame.repetition rows c dim)
    · simp only [V19NPSlotFinish.controller,Option.elim_some,dite_eq_right slot]
      exact abort dim S.dim

end Registered

section Stream

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (U : Family R) (A : U.Program) (n : ℕ) (T : V19NPRowRegister.Register (U.Control A n))
  (D : WitnessPreservingReduction K R) (gens : U.Program → ℕ → V19NPGenerator.Generator R)
  (width : ∀ A, ∃ c k : ℕ, ∀ n, (gens A n).width ≤ c * (n + 1) ^ k)
  (key : V19Grid.KeyWire F) (f : FunctionFamily d)

local notation "wire" => V19PublicTheorem.protocol key f
local notation "family" => V19NPGenerator.install U gens
local notation "count" => V19NPGenerator.slots U gens D width A n
local notation "S" => V19NPRegisteredOpening.shared family A wire n T count
local notation "last" => V19NPRegisteredOpening.terminal (m := count) family A wire n T
local notation "base" => V19NPStreamWire.uniformCircuit U D A wire n gens width
local notation "unguarded" => V19NPSlotFinish.controller U A wire n S last
local notation "guarded" => V19NPOpeningAttack.restrictToTranscript base S unguarded
local notation "live" => V19UniformPublicStop.live key f wire n

private def streamCertificate (t : Transcript) (c : (base).Control) :
    Failure (guarded t c) :=
  guardFailure (controllerFailure U A wire n last (terminalFailure family A wire n T) t c)
    (fun i => (S).transcript i = t)

/-- Execute the registered streaming sender using the original instrument
paths and explicit failure branches, at its original output dimension. -/
def circuit : Circuit :=
  installFailure base S guarded (streamCertificate U A n T D gens width key f)

theorem circuit_score (measureBit : Bool) :
    OpeningMixture.score (NativeSenderOpening.test (circuit U A n T D gens width key f) wire n live)
      wire n measureBit =
    OpeningMixture.score (NativeSenderOpening.test (V19NPRegisteredOpening.circuit U A n T D gens width key f)
      wire n live) wire n measureBit :=
  installed_score base S guarded (streamCertificate U A n T D gens width key f) wire n live measureBit

theorem circuit_signedGap :
    (NativeSenderOpening.test (circuit U A n T D gens width key f) wire n live).signedGap wire n =
    (NativeSenderOpening.test (V19NPRegisteredOpening.circuit U A n T D gens width key f) wire n live).signedGap wire n := by
  change OpeningMixture.score (NativeSenderOpening.test (circuit U A n T D gens width key f) wire n live) wire n false -
      OpeningMixture.score (NativeSenderOpening.test (circuit U A n T D gens width key f) wire n live) wire n true =
    OpeningMixture.score (NativeSenderOpening.test (V19NPRegisteredOpening.circuit U A n T D gens width key f)
      wire n live) wire n false -
      OpeningMixture.score (NativeSenderOpening.test (V19NPRegisteredOpening.circuit U A n T D gens width key f)
        wire n live) wire n true
  rw [circuit_score U A n T D gens width key f false,circuit_score U A n T D gens width key f true]

/-- Combine the explicit preparation failure paths with the concrete
projective continuation measurement on the registered output. -/
def projectiveCircuit : Circuit :=
  { circuit U A n T D gens width key f with
    distinguish := fun _ _ =>
      ((V19NPLeafReadout.sharedPlan family A wire n T count).pad (base).memory).instrument }

theorem projectiveCircuit_eq :
    projectiveCircuit U A n T D gens width key f = circuit U A n T D gens width key f := by
  let C := circuit U A n T D gens width key f
  have readout : (fun (_ : Transcript) (_ : C.Control) =>
      ((V19NPLeafReadout.sharedPlan family A wire n T count).pad (base).memory).instrument) =
        C.distinguish := by
    funext t c
    exact (V19NPLeafReadout.registered_readout U A n T D gens width key f t c).symm
  change { C with distinguish := _ } = C
  rw [readout]

theorem projectiveCircuit_score (measureBit : Bool) :
    OpeningMixture.score (NativeSenderOpening.test
      (projectiveCircuit U A n T D gens width key f) wire n live) wire n measureBit =
    OpeningMixture.score (NativeSenderOpening.test (V19NPRegisteredOpening.circuit U A n T D gens width key f)
      wire n live) wire n measureBit := by
  rw [projectiveCircuit_eq]
  exact circuit_score U A n T D gens width key f measureBit

end Stream

end
end OwfCommit.V19NPStreamFailure
