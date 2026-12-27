import OwfCommit.Simulation.Implementation.SimulatorBackend

/-! A binary workspace with a dedicated match wire for the native tape dilation.
The additional basis labels carry zero initialized amplitude. -/
namespace OwfCommit.SZKPhaseLayout

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol InstrumentDilation Matrix
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.InstrumentDilation.discard_slice from OwfCommit.Quantum.InstrumentDilation
open private OwfCommit.RewindCircuit.projector OwfCommit.RewindCircuit.zeroEmbedding from OwfCommit.Simulation.RewindCircuit

variable {d : ℕ} (I : Instrument Bool d)

abbrev tail := Nat.clog 2 (InstrumentDilation.workspace I)
abbrev width := tail I + 1

def coordinate (d m : ℕ) : Fin d × Bits m ≃ Fin (d * 2^m) :=
  (Equiv.prodCongr (Equiv.refl _) (PermutationDecoder.binary m)).trans finProdFinEquiv

def matchWire : Fin (width I) := 0

def padded : Layout d where
  workspace := 2 ^ width I
  zero := PermutationDecoder.binary (width I) (fun _ => false)
  matchFlag x := ((coordinate d (width I)).symm x).2 (matchWire I)
  finish := OutputChannel.discard d _

@[simp] theorem workspace_eq : (padded I).workspace = 2 ^ width I := rfl

@[simp] theorem zero_eq : (padded I).zero = PermutationDecoder.binary (width I) (fun _ => false) := rfl

@[simp] theorem matchFlag_coordinate (a : Fin d) (x : Bits (width I)) :
    (padded I).matchFlag (coordinate d (width I) (a,x)) = x (matchWire I) := by
  change ((coordinate d (width I)).symm (coordinate d (width I) (a,x))).2 (matchWire I) = _
  rw [Equiv.symm_apply_apply]

@[simp] theorem zeroInput_coordinate (a b : Fin d) (x : Bits (width I)) :
    (padded I).zeroInput (coordinate d (width I) (a,x)) b =
      if a = b ∧ x = (fun _ => false) then 1 else 0 := by
  change (if coordinate d (width I) (a,x) = coordinate d (width I) (b,fun _ => false)
    then (1 : ℂ) else 0) = _
  simp only [(coordinate d (width I)).injective.eq_iff, Prod.mk.injEq]

theorem matchAction_coordinate (a b : Fin d) (x y : Bits (width I)) :
    (padded I).matchAction (coordinate d (width I) (a,x)) (coordinate d (width I) (b,y)) =
      if (a,x) = (b,y) then (if x (matchWire I) then Complex.I else 1) else 0 := by
  change ((1 : Operator (d * 2 ^ width I)) + (Complex.I - 1) •
    diagonal (fun z : Fin (d * 2 ^ width I) => if (padded I).matchFlag z then (1 : ℂ) else 0))
      (coordinate d (width I) (a,x)) (coordinate d (width I) (b,y)) = _
  by_cases h : (a,x) = (b,y)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    cases hx : x (matchWire I) <;> simp [Matrix.add_apply, Matrix.smul_apply, hx]
  · simp [Matrix.add_apply, Matrix.smul_apply, h]

private theorem blankProjector_coordinate (a b : Fin d) (x y : Bits (width I)) :
    ((padded I).zeroInput * (padded I).zeroInputᴴ)
      (coordinate d (width I) (a,x)) (coordinate d (width I) (b,y)) =
        if (a,x) = (b,y) ∧ x = (fun _ => false) then 1 else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, zeroInput_coordinate, apply_ite, star_one, star_zero]
  by_cases hx : x = (fun _ => false) <;> by_cases hy : y = (fun _ => false)
  · simp [hx,hy]
  · have hne : (fun _ : Fin (width I) => false) ≠ y := Ne.symm hy
    simp [hx,hy,hne]
  · simp [hx]
  · simp [hx]

theorem blankAction_coordinate (a b : Fin d) (x y : Bits (width I)) :
    (padded I).blankAction (coordinate d (width I) (a,x)) (coordinate d (width I) (b,y)) =
      if (a,x) = (b,y) then (if x = (fun _ => false) then Complex.I else 1) else 0 := by
  unfold Layout.blankAction
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, blankProjector_coordinate]
  by_cases h : (a,x) = (b,y)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    by_cases hx : x = (fun _ => false) <;> simp [hx]
  · simp [h]

theorem clog_workspace_le : Nat.clog 2 (padded I).workspace ≤ width I :=
  Nat.clog_le_of_le_pow (b := 2) le_rfl

private theorem rank_lt (b : Bool) : I.rank b < InstrumentDilation.workspace I := by
  let inc : Option (Fin (I.rank b)) → Record I := Option.map (fun k => ⟨b,k⟩)
  have hinj : Function.Injective inc := by
    intro x y h
    cases x <;> cases y <;> simp_all [inc]
  have bound := Fintype.card_le_of_injective inc hinj
  have bound' : I.rank b + 1 ≤ Fintype.card (Record I) := by
    simpa only [Fintype.card_option, Fintype.card_fin] using bound
  exact Nat.lt_of_succ_le bound'

private theorem seed_lt (b : Bool) (k : Fin (I.rank b)) : k.val + 1 < 2 ^ tail I :=
  (Nat.succ_le_of_lt k.isLt).trans_lt ((rank_lt I b).trans_le (Nat.le_pow_clog Nat.one_lt_two _))

private def tag : Record I → Bool
  | none => false
  | some o => o.1

private def indexInHalf : Record I → Fin (2 ^ tail I)
  | none => 0
  | some ⟨b,k⟩ => ⟨k.val+1,seed_lt I b k⟩

private theorem binary_zero (m : ℕ) :
    PermutationDecoder.binary m (fun _ => false) = 0 := by
  induction m with
  | zero =>
    apply Fin.ext
    have h : (PermutationDecoder.binary 0 (fun _ => false)).val < 1 :=
      (PermutationDecoder.binary 0 (fun _ => false)).isLt
    omega
  | succ n ih =>
    have htail : Fin.tail (fun _ : Fin (n+1) => false) = fun _ : Fin n => false := rfl
    have hz : finTwoEquiv.symm false = (0 : Fin 2) := by decide
    apply Fin.ext
    simp [PermutationDecoder.binary, htail, ih, hz]

private def labelCode (o : Record I) : Bits (width I) :=
  Fin.cons (tag I o) ((PermutationDecoder.binary (tail I)).symm (indexInHalf I o))

def label : Record I ↪ Bits (width I) where
  toFun := labelCode I
  inj' := by
    intro x y h
    have tagEq : tag I x = tag I y := by
      simpa only [labelCode, Fin.cons_zero] using congrFun h (0 : Fin (width I))
    have tailEq : indexInHalf I x = indexInHalf I y := by
      simpa only [labelCode, Fin.tail_cons, Equiv.apply_symm_apply] using
        congrArg (fun s : Bits (width I) => PermutationDecoder.binary (tail I) (Fin.tail s)) h
    have valEq := congrArg Fin.val tailEq
    rcases x with _ | ⟨b,x⟩ <;> rcases y with _ | ⟨c,y⟩
    · rfl
    · simp [indexInHalf] at valEq
    · simp [indexInHalf] at valEq
    · change b = c at tagEq
      subst c
      have : x = y := Fin.ext (Nat.succ.inj valEq)
      subst y
      rfl

@[simp] theorem label_blank : label I none = fun _ => false := by
  have h : (PermutationDecoder.binary (tail I)).symm (0 : Fin (2 ^ tail I)) = fun _ => false :=
    (PermutationDecoder.binary (tail I)).injective (by rw [Equiv.apply_symm_apply,binary_zero])
  change Fin.cons (α := fun _ : Fin (width I) => Bool) false ((PermutationDecoder.binary (tail I)).symm 0) = _
  rw [h]
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> simp

@[simp] theorem label_match (b : Bool) (k : Fin (I.rank b)) :
    label I (some ⟨b,k⟩) (matchWire I) = b := by simp [label, labelCode, matchWire, tag]

private def recordMatrix : Record I → Operator d
  | none => 0
  | some ⟨b,k⟩ => I.kraus b k

/-- Initialized columns of the padded tape realization, with every unoccupied word set to zero. -/
def embed : RewindCircuit.Rect d (d * 2 ^ width I) := fun i j =>
  let p := (coordinate d (width I)).symm i
  if h : ∃ a, label I a = p.2 then recordMatrix I h.choose p.1 j else 0

theorem embed_label (a : Fin d) (o : Record I) (j : Fin d) :
    embed I (coordinate d (width I) (a, label I o)) j =
      match o with | none => 0 | some ⟨b,k⟩ => I.kraus b k a j := by
  unfold embed
  rw [Equiv.symm_apply_apply]
  dsimp only
  rw [dite_eq_left (show ∃ o', label I o' = label I o from ⟨o,rfl⟩)]
  rw [(label I).injective (Exists.choose_spec (show ∃ o', label I o' = label I o from ⟨o,rfl⟩))]
  cases o <;> rfl

theorem embed_off_labels (a : Fin d) (x : Bits (width I)) (j : Fin d)
    (missing : x ∉ Set.range (label I)) : embed I (coordinate d (width I) (a,x)) j = 0 := by
  unfold embed
  rw [Equiv.symm_apply_apply]
  exact dite_eq_right missing

/-- Basis injection of the original private state and native Kraus tag into the padded layout. -/
def recordInjection : Fin (d * InstrumentDilation.workspace I) ↪ Fin (d * 2 ^ width I) :=
  (InstrumentDilation.coordinate I).symm.toEmbedding.trans
    ⟨fun p => coordinate d (width I) (p.1,label I p.2), by
      rintro ⟨a,x⟩ ⟨b,y⟩ h
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj ((coordinate d (width I)).injective h)
      exact Prod.ext h₁ ((label I).injective h₂)⟩

@[simp] theorem recordInjection_coordinate (a : Fin d) (o : Record I) :
    recordInjection I (InstrumentDilation.coordinate I (a,o)) =
      coordinate d (width I) (a,label I o) := by
  unfold recordInjection
  change coordinate d (width I) (((InstrumentDilation.coordinate I).symm
    (InstrumentDilation.coordinate I (a,o))).1, label I ((InstrumentDilation.coordinate I).symm
    (InstrumentDilation.coordinate I (a,o))).2) = _
  rw [Equiv.symm_apply_apply]

/-- The rectangular embedding that carries the native columns into the binary workspace. -/
def padding : RewindCircuit.Rect (d * InstrumentDilation.workspace I) (d * 2 ^ width I) :=
  fun a b => if a = recordInjection I b then 1 else 0

theorem padding_embed : padding I * InstrumentDilation.embed I = embed I := by
  ext row j : 1
  obtain ⟨⟨a,x⟩,rfl⟩ := (coordinate d (width I)).surjective row
  rw [Matrix.mul_apply]
  by_cases h : x ∈ Set.range (label I)
  · obtain ⟨o,rfl⟩ := h
    rw [Finset.sum_eq_single (InstrumentDilation.coordinate I (a,o))]
    · simp only [padding, recordInjection_coordinate, eq_self, ite_true, one_mul,
        InstrumentDilation.embed_coordinate, embed_label]
      rcases o with _ | ⟨b,k⟩ <;> rfl
    · intro k _ hk
      have hne : coordinate d (width I) (a,label I o) ≠ recordInjection I k := by
        rw [← recordInjection_coordinate]
        exact fun he => hk ((recordInjection I).injective he).symm
      simp [padding,hne]
    · simp
  · rw [embed_off_labels I a x j h]
    apply Finset.sum_eq_zero
    intro k _
    have hne : coordinate d (width I) (a,x) ≠ recordInjection I k := by
      intro he
      obtain ⟨⟨b,o⟩,rfl⟩ := (InstrumentDilation.coordinate I).surjective k
      rw [recordInjection_coordinate] at he
      exact h ⟨o,(congrArg Prod.snd ((coordinate d (width I)).injective he)).symm⟩
    simp [padding,hne]

private theorem sum_label {A B C : Type*} [Fintype A] [Fintype B] [AddCommMonoid C]
    (f : A ↪ B) (F : B → C) (off : ∀ b, b ∉ Set.range f → F b = 0) :
    ∑ b, F b = ∑ a, F (f a) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f)), Finset.sum_map]
  intro b _ hb
  exact off b (by rintro ⟨a,rfl⟩; exact hb (Finset.mem_map.mpr ⟨a, Finset.mem_univ _,rfl⟩))

/-- Padding preserves the norm of the complete coherent initialized output. -/
theorem embed_isometry : (embed I)ᴴ * embed I = 1 := by
  ext i j : 1
  change ((embed I)ᴴ * embed I) i j = (1 : Operator d) i j
  rw [Matrix.mul_apply, ← (coordinate d (width I)).sum_comp]
  simp only [Matrix.conjTranspose_apply]
  let term (a : Fin d) (x : Bits (width I)) :=
    star (embed I (coordinate d (width I) (a,x)) i) * embed I (coordinate d (width I) (a,x)) j
  change (∑ p : Fin d × Bits (width I), term p.1 p.2) = _
  rw [Fintype.sum_prod_type_right' term, Finset.sum_comm]
  have shrink (a : Fin d) : ∑ x, term a x = ∑ o, term a (label I o) :=
    sum_label (label I) (term a) (fun x h => by simp [term, embed_off_labels I a x i h])
  calc
    (∑ a, ∑ x, term a x) = ∑ a, ∑ o, term a (label I o) :=
      Finset.sum_congr rfl (fun a _ => shrink a)
    _ = (1 : Operator d) i j := by
      rw [Finset.sum_comm, Fintype.sum_option, Fintype.sum_sigma]
      simp only [term, embed_label, star_zero, zero_mul, Finset.sum_const_zero, zero_add]
      simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] using
        congrFun (congrFun I.complete i) j

private def slice (x : Bits (width I)) : Operator d :=
  (padded I).matchKraus (embed I) (PermutationDecoder.binary (width I) x)

private theorem slice_entry (x : Bits (width I)) (a j : Fin d) :
    slice I x a j = (if x (matchWire I) then (1 : ℂ) else 0) *
      embed I (coordinate d (width I) (a,x)) j := by
  unfold slice Layout.matchKraus
  change ((OutputChannel.discard d (2 ^ width I)).kraus ((PermutationDecoder.binary (width I)) x) *
    ((show Operator (d * 2 ^ width I) from (padded I).projector) * embed I)) a j = _
  rw [OwfCommit.InstrumentDilation.discard_slice]
  change (diagonal (fun y : Fin (d * 2 ^ width I) => if (padded I).matchFlag y then (1 : ℂ) else 0) * embed I)
    (coordinate d (width I) (a,x)) j = _
  rw [Matrix.diagonal_mul, matchFlag_coordinate]

private theorem slice_label (o : Record I) : slice I (label I o) =
    match o with | none => 0 | some ⟨b,k⟩ => if b then I.kraus b k else 0 := by
  ext a j : 1
  rw [slice_entry, embed_label]
  rcases o with _ | ⟨b,k⟩
  · simp
  · cases b <;> simp

private theorem slice_off (x : Bits (width I)) (missing : x ∉ Set.range (label I)) : slice I x = 0 := by
  ext a j : 1
  rw [slice_entry, embed_off_labels I a x j missing, mul_zero, Matrix.zero_apply]

/-- The designated match wire and the padded discard channel recover the original native
true branch on arbitrary joint input, including entanglement with the reference. -/
theorem readMatch_embed {r : ℕ} (ρ : JointOperator d r) :
    (padded I).readMatch (r := r) (embed I) (jointToOperator ρ) = jointToOperator (I.branch true ρ) := by
  rw [Layout.readMatch, KrausEquality.flattenedAction_joint]
  congr 1
  change (∑ j : Fin (2 ^ width I), _) = _
  rw [← (PermutationDecoder.binary (width I)).sum_comp]
  let term (x : Bits (width I)) := extendReference d r (slice I x) * ρ * (extendReference d r (slice I x))ᴴ
  change (∑ x,term x) = _
  rw [sum_label (label I) term, Fintype.sum_option, Fintype.sum_sigma, Fintype.sum_bool]
  · simp only [term, slice_label, Bool.false_eq_true, ite_true, ite_false, map_zero,
      Matrix.zero_mul, Finset.sum_const_zero, zero_add, add_zero, Instrument.branch]
  · intro x h
    simp [term, slice_off I x h]

end
end OwfCommit.SZKPhaseLayout
