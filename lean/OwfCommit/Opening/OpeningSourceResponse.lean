import OwfCommit.Model.SharedOpeningProgram
import OwfCommit.Arguments.Provers.ResponseOracle
import OwfCommit.Simulation.Implementation.ForwardLift

/-! Lift the very same physical answer word that defines the measured graph
prover into the opening reduction's coherent response space. The extra native
blank record requires a coordinate exchange and no new choice of unitary. -/
namespace OwfCommit.OpeningSourceResponse

open ArgumentReduction ClassicalInteraction GraphInteraction HamiltonianProtocol Matrix
open ProverInstruments ProverResponseLaw RewindCircuit SimulatorCost
open SharedOpening NPLocalResponse SZKForwardLift

noncomputable section
set_option maxHeartbeats 1100000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.NativeResponseSectors.insert_gram OwfCommit.NativeResponseSectors.insert_mul_entry
  OwfCommit.NativeResponseSectors.insert_mul_outside from OwfCommit.Extraction.NativeResponseSectors
open private OwfCommit.InstrumentDilation.discard_slice from OwfCommit.Quantum.InstrumentDilation
open private OwfCommit.NPLocalResponse.insert_comp from OwfCommit.Arguments.Provers.LocalResponse
open private OwfCommit.RewindCircuit.zeroEmbedding from OwfCommit.Simulation.RewindCircuit

section Measured

variable {d : ℕ} (W : Word d d) {C : Type} (report : Fin (2^W.env) → Option (Message × C))

local notation "I" => (W.record report).instrument
local notation "work" => d * InstrumentDilation.workspace I

private def liveRecord (i : Fin (2^W.env)) : InstrumentDilation.Record I :=
  some ⟨i,(0 : Fin 1)⟩

/-- A physical workspace row is the same private basis index and its
measured outcome, with the single Kraus sub-index fixed to zero. -/
def liveCoord : Fin (d*2^W.env) ↪ Fin work :=
  finProdFinEquiv.symm.toEmbedding.trans
    ⟨fun a => InstrumentDilation.coordinate I (a.1,liveRecord W report a.2),by
      intro a b eq
      have pair := (InstrumentDilation.coordinate I).injective eq
      have fine := Option.some.inj (congrArg Prod.snd pair)
      apply Prod.ext
      · exact congrArg (fun z : Fin d × InstrumentDilation.Record I => z.1) pair
      · exact congrArg Sigma.fst fine⟩

@[simp] theorem liveCoord_at (a : Fin d) (i : Fin (2^W.env)) :
    liveCoord W report (finProdFinEquiv (a,i)) = InstrumentDilation.coordinate I (a,liveRecord W report i) := by
  change InstrumentDilation.coordinate I
    ((finProdFinEquiv.symm (finProdFinEquiv (a,i))).1,
      liveRecord W report (finProdFinEquiv.symm (finProdFinEquiv (a,i))).2) = _
  rw [Equiv.symm_apply_apply]

def blankCoord : Fin d ↪ Fin work :=
  ⟨fun a => InstrumentDilation.coordinate I (a,none),fun _ _ h =>
    congrArg Prod.fst ((InstrumentDilation.coordinate I).injective h)⟩

@[simp] theorem blankCoord_is_zero : ProverResponseLaw.insert (blankCoord W report) =
    OwfCommit.RewindCircuit.zeroEmbedding d (InstrumentDilation.blank I) := rfl

private theorem blank_not_live (a : Fin d) : blankCoord W report a ∉ Set.range (liveCoord W report) := by
  rintro ⟨z,same⟩
  obtain ⟨⟨b,i⟩,rfl⟩ := (finProdFinEquiv (m := d) (n := 2^W.env)).surjective z
  rw [liveCoord_at] at same
  have bad := congrArg Prod.snd ((InstrumentDilation.coordinate I).injective same)
  cases bad

/-- There is no independent native column equation. Each live slice is the
actual Kraus slice of the physical initialized word; the reserved row is zero. -/
theorem measured_embed : ProverResponseLaw.insert (liveCoord W report) * W.columns =
    InstrumentDilation.embed I := by
  ext j k : 1
  obtain ⟨⟨a,record⟩,rfl⟩ := (InstrumentDilation.coordinate I).surjective j
  cases record with
  | none =>
    rw [InstrumentDilation.embed_coordinate]
    exact OwfCommit.NativeResponseSectors.insert_mul_outside _ _ _ _ (blank_not_live W report a)
  | some fine =>
    obtain ⟨i,x⟩ := fine
    change Fin 1 at x
    have unique : x = 0 := Subsingleton.elim _ _
    subst x
    change (ProverResponseLaw.insert (liveCoord W report) * W.columns)
      (InstrumentDilation.coordinate I (a,liveRecord W report i)) k = _
    rw [InstrumentDilation.embed_coordinate,← liveCoord_at W report a i,
      OwfCommit.NativeResponseSectors.insert_mul_entry]
    change W.columns (finProdFinEquiv (a,i)) k =
      ((OutputChannel.discard d (2^W.env)).kraus i * W.columns) a k
    exact (OwfCommit.InstrumentDilation.discard_slice i W.columns a k).symm

private theorem blank_apart :
    (ProverResponseLaw.insert (blankCoord W report))ᴴ *
      ProverResponseLaw.insert (W.blank.trans (liveCoord W report)) = 0 := by
  apply ResponseReflection.disjoint
  intro a b h
  exact blank_not_live W report a ⟨W.blank b,h.symm⟩

/-- A known basis exchange moves the native blank into the initialized
basis columns of the same physical word. -/
def exchangeBlank : Matrix.unitaryGroup (Fin work) ℂ :=
  ResponseReflection.gate _ _ (OwfCommit.NativeResponseSectors.insert_gram _)
    (OwfCommit.NativeResponseSectors.insert_gram _) (blank_apart W report)

theorem exchangeBlank_initialized : (exchangeBlank W report).val * ProverResponseLaw.insert (blankCoord W report) =
    ProverResponseLaw.insert (W.blank.trans (liveCoord W report)) :=
  ResponseReflection.initialized _ _ (OwfCommit.NativeResponseSectors.insert_gram _) (blank_apart W report)

/-- Keep the original gate list in chronological order on the live sector.
Each instruction is the direct-sum lift of that very physical instruction. -/
def liftedWord : List (Step (SZKForwardLift.gateSet FiniteGateSet.gates) work) :=
  SZKForwardLift.liftWord (liveCoord W report) W.gates

@[simp] theorem liftedWord_length : (liftedWord W report).length = W.gates.length :=
  SZKForwardLift.liftWord_length ..

/-- The exchange runs first, followed by the lifted physical answer word.
The result is defined even for an empty physical gate list. -/
def nativeCall : Matrix.unitaryGroup (Fin work) ℂ :=
  (MeasuredGateError.wordUnitary (liftedWord W report)) * exchangeBlank W report

theorem nativeCall_initialized : (nativeCall W report).val *
    OwfCommit.RewindCircuit.zeroEmbedding d (InstrumentDilation.blank I) = InstrumentDilation.embed I := by
  rw [← blankCoord_is_zero W report]
  change (run (liftedWord W report) * (exchangeBlank W report).val) *
    ProverResponseLaw.insert (blankCoord W report) = _
  rw [Matrix.mul_assoc,exchangeBlank_initialized,← OwfCommit.NPLocalResponse.insert_comp]
  change run (liftedWord W report) *
    (SZKForwardLift.injection (liveCoord W report) * ProverResponseLaw.insert W.blank) = _
  rw [← Matrix.mul_assoc, liftedWord, SZKForwardLift.run_liftWord_injection,Matrix.mul_assoc]
  exact measured_embed W report

end Measured

section UniformGraph

open SharedOpeningProgram

open private OwfCommit.SharedOpeningProgram.fromBlock OwfCommit.SharedOpeningProgram.noGate
  from OwfCommit.Model.SharedOpeningProgram

private theorem cast_blank {d e : ℕ} (h : d=e) (w : Word d d)
    (blank : ∀ i, w.blank i = finProdFinEquiv (i,0)) (i : Fin e) :
    (h ▸ w : Word e e).blank i = finProdFinEquiv (i,0) := by
  subst e
  exact blank i

theorem adaptivePhysical_blank (H : Hardware) (n d : ℕ) (query : Query) (i : Fin d) :
    (adaptivePhysical H n d query).1.blank i = finProdFinEquiv (i,0) := by
  unfold adaptivePhysical
  generalize h : adaptive H n d query.encode = selected
  cases selected with
  | none => rfl
  | some w =>
    unfold adaptive at h
    cases ran : H.gates.run n query.encode with
    | none => simp [ran] at h
    | some out =>
      cases dec : GateStream.decode out.output with
      | none => simp [ran,dec] at h
      | some block =>
        by_cases dim : 2^Nat.clog 2 d = d
        · by_cases fit : Nat.clog 2 d ≤ block.qubits
          · simp [ran,dec,dim,fit] at h
            subst w
            exact cast_blank dim (OwfCommit.SharedOpeningProgram.fromBlock _ _ fit) (fun _ => rfl) i
          · simp [ran,dec,dim,fit] at h
        · simp [ran,dim] at h

variable {R : Relation} (A : Program R) (P : BitProtocol) (n : ℕ)
  (x : Message) (G : GraphInstance) (j : ℕ) (t : Commitments G.vertices) {d : ℕ} (c : Message) (ρ : State d)

local notation "U" => (NPGenerator.install (uniformFamily R) uniformGenerators)
local notation "history" => (Prepared.live x G j t ⟨d,c,ρ⟩ : Prepared ((U).machines.Memory A n) P n)
local notation "answer" b => adaptivePhysical A.toHardware n d (Query.answer n ⟨x,G,j,t,c,d⟩ b)

/-- The actual reached history's coherent answer call is derived directly
from the fixed program, with the original observer and refusal branch. -/
def answerCall (b : Bool) : Matrix.unitaryGroup (Fin (response U A P n b history).outDim) ℂ :=
  nativeCall (answer b).1 (SharedOpening.report (guarded A.observer) n (answer b).2)

theorem answerCall_initialized (b : Bool) :
    (answerCall A P n x G j t c ρ b).val * OwfCommit.RewindCircuit.zeroEmbedding
      (response U A P n b history).dim
      (InstrumentDilation.blank (response U A P n b history).action.instrument) =
      (response U A P n b history).dilation :=
  nativeCall_initialized (answer b).1 (SharedOpening.report (guarded A.observer) n (answer b).2)

/-- The leaf's reflection is now an actual coherent call, a basis exchange,
and the inverse call. Neither the conditional density matrix nor a fresh
unitary completion is used to choose its gates. -/
theorem reflected_answer (b : Bool) :
    (responseGate history b).val =
      (NPResponseOracle.extendedCall history b (answerCall A P n x G j t c ρ b)).val *
      (NPResponseOracle.blankSwap history b).val *
      (NPResponseOracle.extendedCall history b (answerCall A P n x G j t c ρ b)).valᴴ :=
  NPResponseOracle.responseGate_of_unitary history b _ (answerCall_initialized A P n x G j t c ρ b)

/-- Place the physical answer memory and environment in the chosen challenge
sector. The other challenge, the input sector, and both native blank records
are spectators. -/
def placedCoord (b : Bool) : Fin (d*2^(answer b).1.env) ↪ Fin (workDim history) :=
  (liveCoord (answer b).1 (SharedOpening.report (guarded A.observer) n (answer b).2)).trans
    (outCoord history b)

def placedWord (b : Bool) : List (Step (SZKForwardLift.gateSet FiniteGateSet.gates) (workDim history)) :=
  liftWord (placedCoord A P n x G j t c ρ b) (answer b).1.gates

@[simp] theorem placedWord_length (b : Bool) :
    (placedWord A P n x G j t c ρ b).length = (answer b).1.gates.length := liftWord_length ..

theorem placedWord_size (b : Bool) :
    (answer b).1.env + (placedWord A P n x G j t c ρ b).length ≤ A.gates.fuel n := by
  rw [placedWord_length]
  exact adaptivePhysical_size A.toHardware n d _

private theorem input_away_from_place (b : Bool) (i : Fin d) (j' : Fin (d*2^(answer b).1.env)) :
    initCoord history i ≠ placedCoord A P n x G j t c ρ b j' := by
  cases b <;> intro eq
  all_goals
    change finSumFinEquiv (.inl i) = finSumFinEquiv (.inr _) at eq
    cases finSumFinEquiv.injective eq

local notation "W" b => placedWord A P n x G j t c ρ b
local notation "E" b => placedCoord A P n x G j t c ρ b
local notation "J" => ProverResponseLaw.insert (initCoord history)
local notation "S" b => ProverResponseLaw.insert ((answer b).1.blank.trans (E b))

theorem placedWord_fixes_input (b : Bool) : run (W b) * J = J := by
  have zero : (injection (E b))ᴴ * J = 0 := by
    apply ResponseReflection.disjoint
    intro j' i eq
    exact input_away_from_place A P n x G j t c ρ b i j' eq.symm
  rw [placedWord,run_liftWord,extend_eq]
  simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.mul_assoc,zero,Matrix.mul_zero,Matrix.one_mul,
    sub_zero,zero_add]

theorem placedWord_on_blank (b : Bool) : run (W b) * (S b) = responseColumns history b := by
  rw [← OwfCommit.NPLocalResponse.insert_comp]
  change run (W b) * (injection (E b) * ProverResponseLaw.insert (answer b).1.blank) = _
  rw [← Matrix.mul_assoc,placedWord,run_liftWord_injection,Matrix.mul_assoc]
  change ProverResponseLaw.insert (E b) * (answer b).1.columns = _
  rw [placedCoord,← OwfCommit.NPLocalResponse.insert_comp,Matrix.mul_assoc,measured_embed]
  rfl

/-- A single basis exchange from the input directly to the physical blank
avoids a separate exchange through the reserved native blank record. -/
def placedSwap (b : Bool) : Matrix.unitaryGroup (Fin (workDim history)) ℂ :=
  ResponseReflection.gate J (S b) (OwfCommit.NativeResponseSectors.insert_gram _)
    (OwfCommit.NativeResponseSectors.insert_gram _) (ResponseReflection.disjoint _ _
      fun i j' => input_away_from_place A P n x G j t c ρ b i ((answer b).1.blank j'))

/-- Execute the inverse of the physical word on the chosen sector, exchange
matching basis columns, then execute the original physical word there. -/
theorem reflected_placed_word (b : Bool) :
    (responseGate history b).val = run (W b) * (placedSwap A P n x G j t c ρ b).val * (run (W b))ᴴ := by
  have h := ResponseReflection.transport J (S b) (MeasuredGateError.wordUnitary (W b))
  change ResponseReflection.matrix (run (W b) * J) (run (W b) * S b) = _ at h
  rw [placedWord_fixes_input,placedWord_on_blank] at h
  exact h

theorem placed_operation_independent (b : Bool) (ρ' : State d) :
    placedWord A P n x G j t c ρ b = placedWord A P n x G j t c ρ' b ∧
      placedSwap A P n x G j t c ρ b = placedSwap A P n x G j t c ρ' b :=
  ⟨rfl,rfl⟩

end UniformGraph
end
end OwfCommit.OpeningSourceResponse
