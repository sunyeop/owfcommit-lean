import OwfCommit.Recording.HeavySources.PublicRecorder

/-! The two native attack stages for the raw-log recorder. The backend
retains the measured classical target together with the corresponding
operational memory, and resumes that memory after the independent key. -/
namespace OwfCommit.HeavyCollisionProgram

open NativeSenderOpening PublicHashKey
open scoped Classical
noncomputable section

open private OwfCommit.PublicModel.positive from OwfCommit.Binding.Reduction.PublicModel
open private OwfCommit.RawSource.physicalOps OwfCommit.RawSource.rawInit
  OwfCommit.RawSource.rawRoot from OwfCommit.Extraction.RawSource
open private OwfCommit.OrderedCollision.save from OwfCommit.Binding.Ordered.OrderedCollision
open private OwfCommit.OrderedPublic.componentFirst OwfCommit.OrderedPublic.copyFirst from OwfCommit.Binding.Ordered.OrderedPublic

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool}
  (Q : PublicModel.Recorder I f n normal sign)

private abbrev recording :=
  GuardedTransfer.recorder I f Q.circuit n normal
    (OwfCommit.RawSource.physicalOps (ProtocolGrid.schedule I.wire f) n Q.ops)
    (OwfCommit.RawSource.rawInit I f n Q.initial)
    (OwfCommit.RawSource.rawRoot I f Q.circuit n Q.base) some (W := Q.W)

abbrev Memory := OrderedPublic.Memory I f Q.circuit n (recording Q) (W := Q.W)

/-- Run the guarded physical prefix, including its raw source and root
recording, and announce a word from the selected slot. -/
def first : PMF (Bits (F.width n) × Memory Q) :=
  OrderedPublic.first I f Q.circuit (ExchangeGrammar.rule I.wire f) n (recording Q)
    (fun _ p => p.lists) (fun _ => false)

/-- Resume the same private memory by injecting the native challenge in
the selected copy. Padding, absent words and failed continuations may abort. -/
def second (key : Index.Keys F n) (target : Bits (F.width n))
    (memory : Memory Q) : PMF (Option (Bits (F.width n))) :=
  OrderedPublic.second I f Q.circuit (ExchangeGrammar.rule I.wire f) n (recording Q)
    (fun _ p => p.lists) Q.reflects sign (OwfCommit.PublicModel.positive I f normal) key target memory

/-- The actual native stages produce the entire collision law. -/
theorem collision_eq : Q.collision = (first Q).bind (fun packet =>
    (Index.keys F n).bind fun key =>
      (second Q key packet.1 packet.2).map (CompilerTarget.accepts (F.shiftedHash n key) packet.1)) := rfl

private theorem map_finite {X Y : Type} {μ : PMF X} (finite : μ.support.Finite) (g : X → Y) :
    (μ.map g).support.Finite := by
  rw [PMF.support_map]
  exact finite.image _

private theorem bind_finite {X Y : Type} {μ : PMF X} {g : X → PMF Y} (finite : μ.support.Finite)
    (finiteG : ∀ x ∈ μ.support, (g x).support.Finite) : (μ.bind g).support.Finite := by
  rw [PMF.support_bind]
  exact finite.biUnion finiteG

private theorem selection_finite {J : ℕ} {M : Fin J → Type} (dummy : Bits (F.width n))
    (start : (j : Fin J) → PMF (Bits (F.width n) × M j))
    (finite : ∀ j, (start j).support.Finite) :
    (OrderedSelection.first n dummy start).support.Finite := by
  unfold OrderedSelection.first
  apply bind_finite (Set.toFinite _)
  rintro (_ | j) _
  · rw [PMF.support_pure]
    exact Set.finite_singleton _
  · exact map_finite (finite j) _

private theorem copy_finite {C : Circuit} (D : PrivateStopping.Recording C) (R : PublicStop.Rule)
    (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n)) {W : ℕ} [NeZero W]
    (choose : PrivateStopping.Predicate D (ProtocolGrid.schedule I.wire f) n)
    (active : PrivateStopping.Active (ProtocolGrid.schedule I.wire f) n)
    (slots : D.Memory → Fin ((ProtocolGrid.schedule I.wire f).copies.count n) → RecordedRun.Slots F n W)
    (dummy : Bits (F.width n)) :
    (OrderedCollision.first I f D R n i choose active slots dummy).support.Finite := by
  let A := ProtocolGrid.schedule I.wire f
  unfold OrderedCollision.first
  apply bind_finite (Set.toFinite _)
  intro z _
  apply bind_finite
    (PendingPrefix.finite D A n R choose active (KeyInjection.inject A n i (fun _ => false) z)
      (PreKeyExecution.boundary A n i))
  intro p _
  unfold OwfCommit.OrderedCollision.save
  apply bind_finite
  · cases p with
    | none =>
      change (PMF.pure none : PMF (Option (OrderedArrival.Saved D))).support.Finite
      rw [PMF.support_pure]
      exact Set.finite_singleton _
    | some p =>
      unfold OrderedArrival.emission
      exact map_finite (PendingPrefix.emit_finite D _ p) _
  · intro saved _
    exact map_finite (Set.toFinite _) _

/-- The retained state need not range over a finite type globally. At a fixed
length only finitely many complete target and memory packets are reached. -/
theorem first_finite : (first Q).support.Finite := by
  unfold first OrderedPublic.first
  apply selection_finite
  intro c
  unfold OwfCommit.OrderedPublic.componentFirst
  apply selection_finite
  intro j
  unfold OwfCommit.OrderedPublic.copyFirst
  exact copy_finite _ _ _ _ _ _ _

/-- First report labels retain the actual target and its operational memory. -/
abbrev FirstPacket := (first Q).support

noncomputable instance : Fintype (FirstPacket Q) := (first_finite Q).fintype

/-- The finite first-stage law with its paired target and memory decoder. -/
def finiteFirst : PMF (FirstPacket Q) :=
  (first Q).bindOnSupport fun p live => PMF.pure ⟨p,live⟩

theorem finiteFirst_decode : (finiteFirst Q).map Subtype.val = first Q := by
  unfold finiteFirst
  change ((first Q).bindOnSupport _).bind (PMF.pure ∘ Subtype.val) = first Q
  rw [← PMF.bindOnSupport_eq_bind ((first Q).bindOnSupport _), PMF.bindOnSupport_bindOnSupport]
  simp only [PMF.bindOnSupport_eq_bind, PMF.pure_bind, Function.comp_apply, PMF.bind_pure]

/-- The post-key continuation on a feasible packet, with a finite option
type for the answer. -/
def finiteSecond (key : Index.Keys F n) (p : FirstPacket Q) : PMF (Option (Bits (F.width n))) :=
  second Q key p.1.1 p.1.2

/-- The finite interface follows the same schedule with the same measured
target and retained posterior. -/
theorem finite_collision_eq : Q.collision = (finiteFirst Q).bind (fun p =>
    (Index.keys F n).bind fun key =>
      (finiteSecond Q key p).map (CompilerTarget.accepts (F.shiftedHash n key) p.1.1)) := by
  rw [collision_eq, ← finiteFirst_decode Q, PMF.bind_map]
  rfl

/-- The execution backend for a single uniform attack supplies the native
block-level preparation and response. The latter is required only on live
inputs to the game, with the retained memory paired with its target. -/
structure Stages (attack : F.Attack) where
  save : Memory Q → F.Memory attack n
  first_law : F.first attack n = (first Q).map
    (fun p => (NativeTargetHash.pack.symm p.1,save p.2))
  second_law : ∀ (key : F.Key n) (shift : Bits (F.input n)) (p : Bits (F.width n) × Memory Q),
    key ∈ (F.keygen n).support → p ∈ (first Q).support →
    F.second attack n key shift (NativeTargetHash.pack.symm p.1) (save p.2) =
      (second Q (key,shift) p.1 p.2).map (Option.map NativeTargetHash.pack.symm)

private theorem bind_congr_support {X Y : Type} (p : PMF X) {f g : X → PMF Y}
    (agree : ∀ x ∈ p.support, f x = g x) : p.bind f = p.bind g := by
  rw [← PMF.bindOnSupport_eq_bind p f, ← PMF.bindOnSupport_eq_bind p g]
  congr 1
  funext x h
  exact agree x h

theorem Stages.packed_first {attack : F.Attack} (S : Stages Q attack) :
    F.targetHashGame.first attack n = (first Q).map (fun p => (p.1,S.save p.2)) := by
  change (F.first attack n).map _ = _
  rw [S.first_law, PMF.map_comp]
  simp only [Function.comp_def, Equiv.apply_symm_apply]

theorem Stages.packed_second {attack : F.Attack} (S : Stages Q attack) (key : Index.Keys F n)
    (p : Bits (F.width n) × Memory Q) (legalKey : key ∈ (Index.keys F n).support)
    (reachable : p ∈ (first Q).support) :
    F.targetHashGame.second attack n key p.1 (S.save p.2) = second Q key p.1 p.2 := by
  obtain ⟨key, shift⟩ := key
  have key_mem : key ∈ (F.keygen n).support := by
    change (key,shift) ∈ ((F.keygen n).bind fun k =>
      (PMF.uniformOfFintype (Bits (F.input n))).map (k, ·)).support at legalKey
    obtain ⟨k,hk,hm⟩ := (PMF.mem_support_bind_iff _ _ _).mp legalKey
    obtain ⟨s,_,hs⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
    have same : k = key := congrArg Prod.fst hs
    exact same ▸ hk
  change (F.second attack n key shift (NativeTargetHash.pack.symm p.1) (S.save p.2)).map
    (Option.map NativeTargetHash.pack) = _
  rw [S.second_law key shift p key_mem reachable, PMF.map_comp]
  have roundTrip : Option.map NativeTargetHash.pack ∘ Option.map NativeTargetHash.pack.symm =
      (id : Option (Bits (F.width n)) → Option (Bits (F.width n))) := by
    funext word
    cases word <;> simp
  rw [roundTrip, PMF.map_id]

/-- Both Boolean outcomes match, with the original weights of abort and
padding. -/
theorem Stages.implementsCollision {attack : F.Attack} (S : Stages Q attack) :
    Q.collision = F.targetHashGame.experiment attack n := by
  let respond : Bits (F.width n) × F.Memory attack n → PMF Bool := fun p =>
    (Index.keys F n).bind fun key => (F.targetHashGame.second attack n key p.1 p.2).map
      (CompilerTarget.accepts (F.shiftedHash n key) p.1)
  calc
    Q.collision = (first Q).bind (fun packet => respond (packet.1,S.save packet.2)) := by
      rw [collision_eq]
      apply bind_congr_support
      intro packet hp
      apply bind_congr_support (Index.keys F n)
      intro key hk
      change (second Q key packet.1 packet.2).map _ =
        (F.targetHashGame.second attack n key packet.1 (S.save packet.2)).map _
      exact congrArg (PMF.map (CompilerTarget.accepts (F.shiftedHash n key) packet.1))
        (Stages.packed_second Q S key packet hk hp).symm
    _ = ((first Q).map (fun packet => (packet.1,S.save packet.2))).bind respond := by
      simpa only [Function.comp_def] using
        (PMF.bind_map (first Q) (fun packet => (packet.1,S.save packet.2)) respond).symm
    _ = (F.targetHashGame.first attack n).bind respond :=
      congrArg (fun μ : PMF (Bits (F.width n) × F.Memory attack n) => μ.bind respond)
        (Stages.packed_first Q S).symm
    _ = F.targetHashGame.experiment attack n := by
      apply congrArg ((F.targetHashGame.first attack n).bind)
      funext packet
      rcases packet with ⟨target, memory⟩
      apply congrArg ((Index.keys F n).bind)
      funext key
      congr 1
      funext candidate
      cases candidate <;> rfl

end
end OwfCommit.HeavyCollisionProgram
