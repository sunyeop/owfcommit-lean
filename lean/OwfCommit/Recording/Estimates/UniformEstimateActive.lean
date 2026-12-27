import OwfCommit.Recording.Estimates.UniformEstimateSpectator

/-! The active source slot contains the data used by every gate of a fixed
seed cycle. The remaining bank may be in an arbitrary entangled state. -/
namespace OwfCommit.UniformEstimateActive

open Matrix ClassicalInteraction SourceRootReadout SourceStopExecution SourceStopExecution.Recorder NativeSenderOpening
open ProverInstruments
open HeavyWorkspaceSender HeavyWorkspaceContinuation HeavySourceRepairLaw
open HeavySourceEstimate.FixedSeed
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.HeavyWorkspaceSender.density_injective from OwfCommit.Recording.HeavySources.WorkspaceSender
open private OwfCommit.HeavySourceEstimate.FixedSeed.afterFirst from OwfCommit.Recording.HeavySources.SourceEstimate

section Transport

variable {m w sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
  (L : Layout m w) (S : Operations sites padded m estimates seeds indices fingerprints Image)
  (R : Operations sites padded L.dim estimates seeds indices fingerprints Image)

/-- Locality of the individual source operations, before any estimator
or repair outcome has been measured. -/
structure Lifted : Prop where
  estimate : R.estimate = instrument L S.estimate
  forward : (R.lookahead : Operator L.dim) = L.extend L (S.lookahead : Operator m)
  read : ∀ c g, Quantum.measure (R.read c g) = instrument L (Quantum.measure (S.read c g))
  repair : ∀ e c g z, R.repair e c g z = instrument L (S.repair e c g z)

variable (H : Lifted L S R)

private theorem rotate_reduce (U : unitaryGroup (Fin m) ℂ) (V : unitaryGroup (Fin L.dim) ℂ)
    (eq : (V : Operator L.dim) = L.extend L (U : Operator m)) (ρ : State L.dim) :
    L.reducedState (Quantum.rotate V ρ) = Quantum.rotate U (L.reducedState ρ) := by
  apply OwfCommit.HeavyWorkspaceSender.density_injective
  change L.reduce ((V : Operator L.dim) * ρ.density * (V : Operator L.dim)ᴴ) =
    (U : Operator m) * L.reduce ρ.density * (U : Operator m)ᴴ
  rw [eq, Layout.reduce_conjugate]

include H

private theorem estimate_law (ρ : State L.dim) :
    Quantum.law R.estimate ρ = Quantum.law S.estimate (L.reducedState ρ) := by
  rw [H.estimate, law_lift]

private theorem prepared (ρ : State L.dim) (e : Fin estimates)
    (he : some e ∈ (Quantum.law R.estimate ρ).support) :
    L.reducedState (R.prepared ρ e) = S.prepared (L.reducedState ρ) e := by
  unfold Operations.prepared
  rw [H.estimate] at he ⊢
  rw [rotate_reduce L _ _ H.forward, posterior_lift L S.estimate ρ _ he]

private theorem read_law (ρ : State L.dim) (e : Fin estimates) (c : Fin padded) (g : Fin seeds)
    (he : some e ∈ (Quantum.law R.estimate ρ).support) :
    Quantum.law (Quantum.measure (R.read c g)) (R.prepared ρ e) =
      Quantum.law (Quantum.measure (S.read c g)) (S.prepared (L.reducedState ρ) e) := by
  rw [H.read, law_lift, prepared L S R H ρ e he]

private theorem damaged (ρ : State L.dim) (e : Fin estimates) (c : Fin padded) (g : Fin seeds)
    (z : Record indices fingerprints) (he : some e ∈ (Quantum.law R.estimate ρ).support)
    (hz : z ∈ (Quantum.law (Quantum.measure (R.read c g)) (R.prepared ρ e)).support) :
    L.reducedState (R.repairedInput ρ e c g z) = S.repairedInput (L.reducedState ρ) e c g z := by
  have inverse : ((star R.lookahead) : Operator L.dim) = L.extend L ((star S.lookahead) : Operator m) := by
    change (R.lookahead : Operator L.dim)ᴴ = L.extend L (S.lookahead : Operator m)ᴴ
    rw [H.forward, Layout.extend_adj]
  unfold Operations.repairedInput
  rw [H.read] at hz ⊢
  rw [rotate_reduce L (star S.lookahead) (star R.lookahead) inverse, posterior_lift L (Quantum.measure (S.read c g)) _ z hz,
    prepared L S R H ρ e he]

private theorem repair_law (ρ : State L.dim) (e : Fin estimates) (c : Fin padded) (g : Fin seeds)
    (z : Record indices fingerprints) (he : some e ∈ (Quantum.law R.estimate ρ).support)
    (hz : z ∈ (Quantum.law (Quantum.measure (R.read c g)) (R.prepared ρ e)).support) :
    Quantum.law (R.repair e c g z) (R.repairedInput ρ e c g z) =
      Quantum.law (S.repair e c g z) (S.repairedInput (L.reducedState ρ) e c g z) := by
  rw [H.repair, law_lift, damaged L S R H ρ e c g z he hz]

omit H in
private theorem bind_support {A B : Type} (μ : PMF A) {p q : A → PMF B}
    (same : ∀ x ∈ μ.support, p x = q x) : μ.bind p = μ.bind q := by
  rw [← PMF.bindOnSupport_eq_bind μ p, ← PMF.bindOnSupport_eq_bind μ q]
  exact congrArg (PMF.bindOnSupport μ) (funext fun x => funext (same x))

private theorem draw (ρ : State L.dim) (c : Fin padded) (g : Fin seeds) :
    drawSeed R ⟨true,ρ⟩ c g = drawSeed S ⟨true,L.reducedState ρ⟩ c g := by
  unfold drawSeed
  change (Quantum.law R.estimate ρ).bind _ = (Quantum.law S.estimate (L.reducedState ρ)).bind _
  rw [← estimate_law L S R H ρ]
  apply bind_support
  rintro (_ | e) he
  · rfl
  · unfold OwfCommit.HeavySourceEstimate.FixedSeed.afterFirst
    dsimp only
    rw [← read_law L S R H ρ e c g he]
    apply bind_support
    intro z hz
    rw [repair_law L S R H ρ e c g z he hz]

omit H in
private theorem draw_support (ρ : State L.dim) (c : Fin padded) (g : Fin seeds) (e : Fin estimates)
    (h : Fin seeds) (z : Record indices fingerprints) (ok : Bool)
    (live : some (e,h,z,ok) ∈ (drawSeed R ⟨true,ρ⟩ c g).support) :
    some e ∈ (Quantum.law R.estimate ρ).support ∧
    z ∈ (Quantum.law (Quantum.measure (R.read c h)) (R.prepared ρ e)).support ∧
    ok ∈ (Quantum.law (R.repair e c h z) (R.repairedInput ρ e c h z)).support := by
  unfold drawSeed at live
  obtain ⟨a, ha, report⟩ := (PMF.mem_support_bind_iff _ _ _).mp live
  cases a with
  | none => simp [OwfCommit.HeavySourceEstimate.FixedSeed.afterFirst] at report
  | some a =>
    unfold OwfCommit.HeavySourceEstimate.FixedSeed.afterFirst at report
    obtain ⟨v, hv, repair⟩ := (PMF.mem_support_bind_iff _ _ _).mp report
    obtain ⟨u, hu, eq⟩ := (PMF.mem_support_map_iff _ _ _).mp repair
    have fields : a = e ∧ g = h ∧ v = z ∧ u = ok := by
      simpa only [Option.some.injEq, Prod.mk.injEq] using eq
    obtain ⟨rfl,rfl,rfl,rfl⟩ := fields
    exact ⟨ha,hv,hu⟩

private theorem followup (ρ : State L.dim) (c : Fin padded) (g : Fin seeds)
    (o : Outcome estimates seeds indices fingerprints) (live : o ∈ (drawSeed R ⟨true,ρ⟩ c g).support) :
    first R (R.advance ⟨true,ρ⟩ c o) = first S (S.advance ⟨true,L.reducedState ρ⟩ c o) := by
  rcases o with _ | ⟨e,h,z,ok⟩
  · rfl
  · cases ok with
    | false => rfl
    | true =>
      obtain ⟨he,hz,hr⟩ := draw_support L R ρ c g e h z true live
      unfold Operations.advance first
      simp only [↓reduceIte]
      rw [estimate_law L S R H]
      rw [H.repair] at hr ⊢
      rw [posterior_lift L (S.repair e c h z) _ true hr, damaged L S R H ρ e c h z he hz]

/-- The active-register experiment preserves the joint pair of labels
with exactly the original mass of each coarse bin and each repair flag. -/
theorem pair_lift (ρ : State L.dim) (c : Fin padded) (g : Fin seeds) :
    repairedPairSeed R ⟨true,ρ⟩ c g = repairedPairSeed S ⟨true,L.reducedState ρ⟩ c g := by
  unfold repairedPairSeed
  rw [← draw L S R H ρ c g]
  apply bind_support
  intro o live
  rw [followup L S R H ρ c g o live]

end Transport

section Bank

open RetainedWorkspace HeavyHistoryWorkspace
open private OwfCommit.RetainedWorkspace.layout OwfCommit.RetainedWorkspace.lift from OwfCommit.Simulation.RetainedWorkspace
open private OwfCommit.HeavyHistoryWorkspace.activeBasis from OwfCommit.Recording.HeavySources.HistoryWorkspace
open private OwfCommit.SourceStopExecution.Quantum.projector from OwfCommit.Recording.SourceStopExecution

variable {X : Type} [Fintype X] {d : ℕ} (J : Instrument X d) (W r : ℕ)

private abbrev localDim := d * InstrumentDilation.workspace J
private abbrev localLayout := Layout.product d (InstrumentDilation.workspace J)

/-- Separate only the other slots and the reference from the active slot
and the sender data. The coordinates are the recorder's actual embedding. -/
def activeLayout (head : Fin W) : Layout (localDim J) (spectators J W r head) :=
  ⟨dim J W r,OwfCommit.RetainedWorkspace.layout J W r head⟩

private theorem first_coordinate (head : Fin W) (v : Fin (dim J W r)) :
    ((activeLayout J W r head).coordinates v).1 = OwfCommit.HeavyHistoryWorkspace.activeBasis J W r head v := rfl

private theorem active_extend (head : Fin W) (M : Operator (localDim J)) :
    (activeLayout J W r head).extend (activeLayout J W r head) M = onSlot J W r head M := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem data_onSlot (head : Fin W) (M : Operator d) :
    onSlot J W r head ((localLayout J).extend (localLayout J) M) = onData J W r M := by
  let pack := Fintype.equivFin (Register J W r)
  let L := retainedLayout J W r
  ext p q : 1
  obtain ⟨p,rfl⟩ := pack.surjective p
  obtain ⟨q,rfl⟩ := pack.surjective q
  rw [onSlot_entry]
  change (if (split J W r head p).2 = (split J W r head q).2 then
      (localLayout J).extend (localLayout J) M (finProdFinEquiv (p.1,p.2.1 head))
        (finProdFinEquiv (q.1,q.2.1 head)) else 0) = L.extend L M (pack p) (pack q)
  have coord (s : Register J W r) : L.coordinates.symm (s.1,Fintype.equivFin _ s.2) = pack s := by
    apply L.coordinates.injective
    rw [Equiv.apply_symm_apply]
    change _ = (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin ((Fin W → Work J) × Fin r)))
      (pack.symm (pack s))
    rw [Equiv.symm_apply_apply]
    rfl
  rw [← coord p, ← coord q, Layout.extend_entry]
  have localEntry : (localLayout J).extend (localLayout J) M
      (finProdFinEquiv (p.1,p.2.1 head)) (finProdFinEquiv (q.1,q.2.1 head)) =
      if p.2.1 head = q.2.1 head then M p.1 q.1 else 0 :=
    Layout.extend_entry (localLayout J) (localLayout J) M p.1 q.1 _ _
  rw [localEntry]
  have same : (split J W r head p).2 = (split J W r head q).2 ∧ p.2.1 head = q.2.1 head ↔ p.2 = q.2 := by
    constructor
    · rintro ⟨spectators,active⟩
      apply Prod.ext
      · funext j
        by_cases hj : j = head
        · simpa only [hj] using active
        · exact congrArg (fun s : Spectator J W r head => s.1 ⟨j,hj⟩) spectators
      · exact congrArg (fun s : Spectator J W r head => s.2) spectators
    · intro all
      have active := congrArg (fun s : (Fin W → Work J) × Fin r => s.1 head) all
      exact ⟨congrArg (fun s : (Fin W → Work J) × Fin r => ((fun j : {j : Fin W // j ≠ head} => s.1 j),s.2)) all,active⟩
  simp only [Equiv.apply_eq_iff_eq, ← same, ite_and]

set_option backward.isDefEq.respectTransparency false in
private theorem read_onSlot {Y : Type} [Fintype Y] [DecidableEq Y]
    (head : Fin W) (read : Fin (localDim J) → Y) :
    Quantum.measure (read ∘ OwfCommit.HeavyHistoryWorkspace.activeBasis J W r head) =
      instrument (activeLayout J W r head) (Quantum.measure read) := by
  unfold Quantum.measure instrument
  congr 1
  funext z j
  let L := activeLayout J W r head
  ext a b : 1
  obtain ⟨⟨a,s⟩, rfl⟩ := L.coordinates.symm.surjective a
  obtain ⟨⟨b,t⟩, rfl⟩ := L.coordinates.symm.surjective b
  rw [Layout.extend_entry]
  have readCoord (p : Fin (localDim J) × Fin (spectators J W r head)) :
      read (OwfCommit.HeavyHistoryWorkspace.activeBasis J W r head (L.coordinates.symm p)) = read p.1 :=
    congrArg (fun z => read z.1) (L.coordinates.apply_symm_apply p)
  change diagonal (fun x => if (read ∘ OwfCommit.HeavyHistoryWorkspace.activeBasis J W r head) x = z
      then (1 : ℂ) else 0) (L.coordinates.symm (a,s)) (L.coordinates.symm (b,t)) =
    if s = t then diagonal (fun x => if read x = z then (1 : ℂ) else 0) a b else 0
  have coords : L.coordinates.symm (a,s) = L.coordinates.symm (b,t) ↔ a = b ∧ s = t := by
    rw [L.coordinates.symm.injective.eq_iff, Prod.mk.injEq]
  rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
  simp only [coords, Function.comp_apply, readCoord]
  by_cases eq : a = b <;> by_cases same : s = t <;> simp [eq,same]

variable [NeZero W] {sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
  (single : Operations sites padded (localDim J) estimates seeds indices fingerprints Image)
  (estimate : Instrument (Option (Fin estimates)) d)

/-- Give the actual small cycle the estimator on the sender, tensored
with identity on its active source slot. -/
def localOperations : Operations sites padded (localDim J) estimates seeds indices fingerprints Image :=
  { single with
    estimate := instrument (localLayout J) estimate
    lookahead := TrialDilation.forward J }

private theorem lifted_cycle : Lifted (activeLayout J W r 0) (localOperations J single estimate)
    (UniformEstimateSpectator.unshifted J W r single estimate) where
  estimate := by
    change liftEstimate J W r estimate = instrument (activeLayout J W r 0) (instrument (localLayout J) estimate)
    unfold liftEstimate instrument
    congr 1
    funext e j
    rw [active_extend, data_onSlot]
  forward := rfl
  read c g := read_onSlot J W r 0 (single.read c g)
  repair _ _ _ _ := rfl

/-- The real unrotated bank cycle reduces to the active sender-and-slot
cycle, including both estimates and all conditional repair branches. -/
theorem unshifted_pair (ρ : State (dim J W r)) (c : Fin padded) (g : Fin seeds) :
    repairedPairSeed (UniformEstimateSpectator.unshifted J W r single estimate) ⟨true,ρ⟩ c g =
      repairedPairSeed (localOperations J single estimate) ⟨true,(activeLayout J W r 0).reducedState ρ⟩ c g :=
  pair_lift _ _ _ (lifted_cycle J W r single estimate) ρ c g

end Bank

section Native

open PublicHashKey
open private OwfCommit.UniformEstimateSpectator.atPrefix OwfCommit.UniformEstimateSpectator.localOps
  from OwfCommit.Recording.Estimates.UniformEstimateSpectator
open private OwfCommit.HeavyInstalledEstimate.terminal_lift from OwfCommit.Recording.HeavySources.InstalledEstimate

variable {len : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily len} {n : ℕ}
  {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {k b pairs : ℕ}
  (X : OperationalSourceEstimate.Input I f n normal sign k b pairs)

private abbrev Copy := Fin ((ProtocolGrid.schedule I.wire f).copies.count n)
local notation "Q" => OperationalPooledCHV.Native.recorder (OperationalSourceEstimate.Input.native X)
local notation "banks" => HeavyBankSize.capacity I f n (PublicModel.Recorder.T (Q))
local notation "J" => OwfCommit.UniformEstimateSpectator.atPrefix X
local notation "S" => OwfCommit.UniformEstimateSpectator.localOps X

/-- The exact active-slot operations at a public source prefix. -/
abbrev sourceOperations (i : Copy (I := I) (f := f) (n := n)) (t : Transcript) (ctrl : X.circuit.Control) :=
  localOperations (J i t ctrl) (S i t ctrl) (X.native.estimate i t ctrl)

abbrev sourceLayout (i : Copy (I := I) (f := f) (n := n)) (t : Transcript) (ctrl : X.circuit.Control) :=
  activeLayout (J i t ctrl) banks X.ref (0 : Fin banks)

/-- Exact two-label law of the real unrotated native source cycle reduced
to its sender, active workspace and fresh estimator ancilla. -/
theorem native_unshifted_pair (i : Copy (I := I) (f := f) (n := n)) (t : Transcript) (ctrl : X.circuit.Control)
    (ρ : State (Q).circuit.memory) (slot : Fin (Q).padded) (seed : Fin (2^TreeSourceExtraction.fingerprintBits (len n) b)) :
    repairedPairSeed (UniformEstimateSpectator.beforeRotation X i t ctrl) ⟨true,ρ⟩ slot seed =
      repairedPairSeed (sourceOperations X i t ctrl) ⟨true,(sourceLayout X i t ctrl).reducedState ρ⟩ slot seed :=
  unshifted_pair (J i t ctrl) banks X.ref (S i t ctrl) (X.native.estimate i t ctrl) ρ slot seed

/-- All spectator slots, including their final physical rotation, can be
removed from the joint observed estimate pair. -/
theorem native_pair (i : Copy (I := I) (f := f) (n := n)) (t : Transcript) (ctrl : X.circuit.Control)
    (ρ : State (Q).circuit.memory) (slot : Fin (Q).padded) (seed : Fin (2^TreeSourceExtraction.fingerprintBits (len n) b)) :
    repairedPairSeed ((Q).ops i t ctrl) ⟨true,ρ⟩ slot seed =
      repairedPairSeed (sourceOperations X i t ctrl) ⟨true,(sourceLayout X i t ctrl).reducedState ρ⟩ slot seed :=
  (UniformEstimateSpectator.native_fixedSeed_pair X i t ctrl ρ slot seed).trans
    (native_unshifted_pair X i t ctrl ρ slot seed)

/-- Stretching the estimate from the sender to include the active slot
keeps the exact repeat law and the state collapse shared by the two labels. -/
theorem source_repeat (i : Copy (I := I) (f := f) (n := n)) (t : Transcript) (ctrl : X.circuit.Control)
    (ρ : State (localDim (J i t ctrl))) :
    terminalPair (sourceOperations X i t ctrl) ⟨true,ρ⟩ =
      HeavyInstalledEstimate.repeatLaw (X.native.estimate i t ctrl) ((localLayout (J i t ctrl)).reducedState ρ) := by
  apply OwfCommit.HeavyInstalledEstimate.terminal_lift (localLayout (J i t ctrl)) (X.native.estimate i t ctrl) _ rfl
  exact HeavySourceEstimate.estimator_total _ _ _

end Native
end
end OwfCommit.UniformEstimateActive
