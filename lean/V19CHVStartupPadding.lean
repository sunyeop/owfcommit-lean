import V19CHVRegisteredStartup
import V19CHVStartupWirePadding

/-! The actual startup word is applied on its original wires, with clean
spectators for the CHV banks. An explicit map identifies that clean sector
with the initialized columns of the native recorder layout. -/
namespace OwfCommit.V19CHVStartupPadding

open ClassicalInteraction Matrix NativeSenderOpening ProverInstruments RewindCircuit SimulatorCost V19PublicKey
open V19GateOpening V19UniformInverter V19FiniteFlagPhase V19HeavyParentInstrument V19CandidateDilationStages
open V19CHVRegisteredStartup V19CHVStartupWirePadding V19OperationalPooledCHV
open V19SZKForwardLift (injection injection_gram)
open scoped Classical Kronecker

set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false

noncomputable section

open private OwfCommit.V19CandidateDilation.injection_entry from V19CandidateDilation
open private OwfCommit.V19CandidateDilationStages.blankInjection from V19CandidateDilationStages
open private OwfCommit.V19HeavyHistoryWorkspace.initialCoord OwfCommit.V19HeavyHistoryWorkspace.initialEmbed
  from V19HeavyHistoryWorkspace
open private OwfCommit.V19FreshRootSetup.slots from V19FreshRootSetup
open private OwfCommit.V19CHVRegisteredStartup.scheduled OwfCommit.V19CHVRegisteredStartup.rootBank
  OwfCommit.V19CHVRegisteredStartup.sourceBank OwfCommit.V19CHVRegisteredStartup.sourceAnchor
  OwfCommit.V19CHVRegisteredStartup.sourceSlots from V19CHVRegisteredStartup

private def castAddress {a b : ℕ} (h : a = b) : Fin a ↪ Fin b :=
  ⟨Fin.cast h, fun _ _ eq => Fin.ext (congrArg (fun i : Fin b => i.val) eq)⟩

private theorem injection_trans {a b c : ℕ} (f : Fin a ↪ Fin b) (g : Fin b ↪ Fin c) :
    injection (f.trans g) = injection g * injection f := by
  ext i j : 1
  simp [OwfCommit.V19CandidateDilation.injection_entry,Matrix.mul_apply,mul_ite]

private theorem injection_vec {a b : ℕ} (f : Fin a ↪ Fin b) (v : Fin a → ℂ) (i : Fin a) :
    (injection f *ᵥ v) (f i) = v i := by
  simp [Matrix.mulVec,dotProduct,OwfCommit.V19CandidateDilation.injection_entry,f.injective.eq_iff,ite_mul,
    eq_comm (a := i)]

private def referenceAddress {a b : ℕ} (r : ℕ) (f : Fin a ↪ Fin b) : Fin (a*r) ↪ Fin (b*r) where
  toFun i := finProdFinEquiv (f (finProdFinEquiv.symm i).1,(finProdFinEquiv.symm i).2)
  inj' := by
    intro i j equal
    have p := finProdFinEquiv.injective equal
    exact finProdFinEquiv.symm.injective (Prod.ext (f.injective (congrArg Prod.fst p))
      (congrArg (fun x : Fin b × Fin r => x.2) p))

private theorem injection_reference {a b : ℕ} (r : ℕ) (f : Fin a ↪ Fin b) :
    injection (referenceAddress r f) = RewindCircuit.extend r (injection f) := by
  ext i j : 1
  obtain ⟨⟨i,u⟩,rfl⟩ := (finProdFinEquiv : Fin b × Fin r ≃ Fin (b*r)).surjective i
  obtain ⟨⟨j,v⟩,rfl⟩ := (finProdFinEquiv : Fin a × Fin r ≃ Fin (a*r)).surjective j
  have addr : referenceAddress r f (finProdFinEquiv (j,v)) = finProdFinEquiv (f j,v) := by
    change finProdFinEquiv (f (finProdFinEquiv.symm (finProdFinEquiv (j,v))).1,
      (finProdFinEquiv.symm (finProdFinEquiv (j,v))).2) = _
    rw [Equiv.symm_apply_apply]
  rw [OwfCommit.V19CandidateDilation.injection_entry,addr,RewindCircuit.extend,Matrix.reindex_apply,
    Matrix.submatrix_apply]
  simp only [Equiv.symm_apply_apply,Matrix.kronecker_apply,OwfCommit.V19CandidateDilation.injection_entry,
    Matrix.one_apply,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
  by_cases left : i = f j <;> by_cases right : u = v <;> simp [left,right]

private def bankAddress {Y : Type} [Fintype Y] {d : ℕ} (J : Instrument Y d) (W r : ℕ) (ref : Fin r) :
    Fin d ↪ Fin (V19RetainedWorkspace.dim J W r) where
  toFun := OwfCommit.V19HeavyHistoryWorkspace.initialCoord J W r ref
  inj' := by
    intro i j equal
    exact congrArg Prod.fst ((Fintype.equivFin (V19RetainedWorkspace.Register J W r)).injective equal)

private def instrumentAddress {Y : Type} [Fintype Y] {d : ℕ} (J : Instrument Y d) :
    Fin d ↪ Fin (d*InstrumentDilation.workspace J) where
  toFun i := finProdFinEquiv (i,InstrumentDilation.blank J)
  inj' := fun _ _ eq => congrArg Prod.fst (finProdFinEquiv.injective eq)

/-- The physical input retains the original sender wires and has a clean
suffix. The placement is a literal concatenation in gate basis order. -/
def cleanSuffix (q s : ℕ) : Fin (2^q) ↪ Fin (2^(q+s)) :=
  ⟨fun i => pairBasis q s (i,zeroBasis s),fun _ _ eq => congrArg Prod.fst ((pairBasis q s).injective eq)⟩

theorem padded_column {q : ℕ} (s : ℕ) (word : WireWord q) :
    (fun i => run (padWord s word) i (zeroBasis (q+s))) =
      injection (cleanSuffix q s) *ᵥ (fun i => run word i (zeroBasis q)) := by
  funext k
  obtain ⟨⟨i,z⟩,rfl⟩ := (pairBasis q s).surjective k
  rw [initialized_column]
  by_cases clean : z = zeroBasis s
  · subst z
    rw [ite_eq_left rfl]
    change run word i (zeroBasis q) =
      (injection (cleanSuffix q s) *ᵥ (fun j => run word j (zeroBasis q))) (cleanSuffix q s i)
    exact (injection_vec (cleanSuffix q s) (fun j => run word j (zeroBasis q)) i).symm
  · rw [ite_eq_right clean]
    have off (j : Fin (2^q)) : pairBasis q s (i,z) ≠ cleanSuffix q s j :=
      fun eq => clean (congrArg Prod.snd ((pairBasis q s).injective eq))
    simp only [Matrix.mulVec,dotProduct,OwfCommit.V19CandidateDilation.injection_entry,off,ite_false,
      zero_mul,Finset.sum_const_zero]

section Scheduled

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {k : ℕ}
  (B : V19RootScheduledSetup.Parameters I f n normal sign k) (b : ℕ)

private abbrev Native := OwfCommit.V19CHVRegisteredStartup.scheduled B b

private def scheduledBankAddress : Fin B.circuit.memory ↪ Fin (Native B b).recorder.circuit.memory :=
  let X := Native B b
  (bankAddress (B.trial none) (OwfCommit.V19FreshRootSetup.slots I f n k) B.rootRef B.rootReference).trans
    (bankAddress (OwfCommit.V19CHVRegisteredStartup.sourceAnchor X)
      (OwfCommit.V19CHVRegisteredStartup.sourceSlots I f n k) X.ref X.reference)

private theorem scheduledBankMatrix : injection (scheduledBankAddress B b) =
    OwfCommit.V19CHVRegisteredStartup.sourceBank (Native B b) * OwfCommit.V19CHVRegisteredStartup.rootBank B b := by
  exact injection_trans _ _

variable {G : GateSet} (L : Sender G V19FiniteGateSet.gates B.circuit) {q t e : ℕ}
  (width : B.circuit.memory * L.initial.workspace = 2^q)
  (P : Program (Option (Bits t)) (Native B b).recorder.circuit.memory)
  (capacity : V19CHVSourceInput.dimension P L.initial.workspace ≤ 2^e)

/-- Exact native addresses of the original startup's basis values, with the
root, source, trial workspace and candidate register in their blank sectors. -/
def preparedAddress : Fin (2^q) ↪ Fin (2^(t+1+e)) :=
  (((castAddress width.symm).trans
      (referenceAddress L.initial.workspace (scheduledBankAddress B b))).trans
      (referenceAddress L.initial.workspace (instrumentAddress P.instrument))).trans
    (V19CandidateDilationFlag.blankPlacement capacity)

theorem preparedAddress_column :
    injection (preparedAddress B b L width P capacity) *ᵥ
      (fun i => run (startupWord L.initial width) i (zeroBasis q)) =
    preparedColumnFor P (scheduledVector B b L) capacity := by
  have original : injection (castAddress width.symm) *ᵥ
      (fun i => run (startupWord L.initial width) i (zeroBasis q)) = fun i => startupVector L.initial i := by
    funext i
    change (injection (castAddress width.symm) *ᵥ _) (castAddress width.symm (Fin.cast width i)) = _
    rw [injection_vec,startupWord_column]
    rfl
  rw [preparedAddress,injection_trans,injection_trans,injection_trans,injection_reference,injection_reference,
    scheduledBankMatrix]
  simp only [← Matrix.mulVec_mulVec,original]
  change (OwfCommit.V19CandidateDilationStages.blankInjection capacity) *ᵥ
    (extend L.initial.workspace (V19TrialDilation.init P.instrument) *ᵥ
      (fun i => scheduledVector B b L i)) = _
  rw [preparedColumnFor,Matrix.mulVec_mulVec]

/-- Change coordinates from the physically appended clean sector to the
existing native preparation layout. The map only acts on that sector. -/
def preparationLayout (s : ℕ) : Rect (2^(q+s)) (2^(t+1+e)) :=
  injection (preparedAddress B b L width P capacity) * (injection (cleanSuffix q s))ᴴ

/-- The padded physical startup has exactly the CHV preparation column in
the specified address map. No additional preparation law is assumed. -/
theorem padded_prepares (s : ℕ) :
    preparationLayout B b L width P capacity s *ᵥ
      (fun i => run (padWord s (startupWord L.initial width)) i (zeroBasis (q+s))) =
      preparedColumnFor P (scheduledVector B b L) capacity := by
  rw [padded_column,Matrix.mulVec_mulVec,preparationLayout,Matrix.mul_assoc,injection_gram,Matrix.mul_one]
  exact preparedAddress_column B b L width P capacity

theorem padded_to_candidate (s : ℕ) :
    ((labelWriterFor (e := e) P L.initial.workspace).val * (paddedForwardFor P capacity).val) *ᵥ
      (preparationLayout B b L width P capacity s *ᵥ
        (fun i => run (padWord s (startupWord L.initial width)) i (zeroBasis (q+s)))) =
      V19CandidateDilation.physicalColumnFor P (scheduledVector B b L) capacity := by
  rw [padded_prepares,staged_column_for]

end Scheduled

end

/-- The executable prelude for the fixed interpreter, with all additional
work wires left at zero. -/
def uniformPaddedWord (u : V19UniformSender.Program) (n s : ℕ) : WireWord (startupQubits u n+s) :=
  padWord s (uniformWord u n)

theorem uniformPaddedWord_length (u : V19UniformSender.Program) (n s : ℕ) :
    (uniformPaddedWord u n s).length ≤ u.gates.fuel n := by
  rw [uniformPaddedWord,padWord_length]
  exact uniformWord_length u n

noncomputable section

section Fixed

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (u : V19UniformSender.Program) (sign : Bool) (k n : ℕ)
  (normal : (V19Grid.schedule I.wire f).normal n = true)
  (reflection : V19NativeCHVCompiler.Reflection (I := I) (f := f) V19UniformSender.interpreter u)

private abbrev sender :=
  V19NativeCHVCompiler.interpreterSender V19UniformSender.interpreter u sign k reflection n normal

private abbrev registered := V19UniformSender.registered (V19PublicTheorem.protocol I.wire f) u n

variable (b : ℕ) {t e : ℕ}
  (P : Program (Option (Bits t)) (Native (sender I f u sign k n normal reflection) b).recorder.circuit.memory)
  (capacity : V19CHVSourceInput.dimension P (registered I f u n).initial.workspace ≤ 2^e)

def uniformPreparationLayout (s : ℕ) : Rect (2^(startupQubits u n+s)) (2^(t+1+e)) :=
  preparationLayout (sender I f u sign k n normal reflection) b (registered I f u n)
    (uniform_width (V19PublicTheorem.protocol I.wire f) u n) P capacity s

theorem uniform_prepares (s : ℕ) :
    uniformPreparationLayout I f u sign k n normal reflection b P capacity s *ᵥ
      (fun i => run (uniformPaddedWord u n s) i (zeroBasis (startupQubits u n+s))) =
      preparedColumnFor P (scheduledVector (sender I f u sign k n normal reflection) b (registered I f u n))
        capacity := by
  unfold uniformPaddedWord uniformPreparationLayout
  rw [uniformWord_registered (V19PublicTheorem.protocol I.wire f) u n]
  exact padded_prepares _ _ _ _ _ _ _

end Fixed

end
end OwfCommit.V19CHVStartupPadding
