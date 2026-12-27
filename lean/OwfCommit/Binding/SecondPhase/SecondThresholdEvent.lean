import OwfCommit.Recording.Coverage.SourceMiss
import OwfCommit.Commitment.MaskCandidates

/-! The verified first opening and the two opposite checked outputs behind
the physical threshold-failure event. -/
namespace OwfCommit.SecondThresholdEvent

open NativeSenderOpening NativeHonestTree NativeTape.Reader HonestOpening TwoPhaseCommitment
open PublicHashKey SampledWitness TrialWitness TreeCandidates SecondReadout
open scoped Classical

noncomputable section

/-- A bad source has a light value. A bad parent has strictly more bad
children than its public threshold. -/
def badAt (outside : List ℕ → ℕ) (light : Message → Prop) : Shape → List ℕ → FirstTree → Prop
  | .source _ _ _, _, .leaf _ y => light y
  | .parent _ _ _ m children, path, .parent _ k opened =>
    if h : m = k then
      outside path < (Finset.univ.filter fun j : Fin m =>
        badAt outside light (children j) (path ++ [j.val]) (opened (Fin.cast h j))).card
    else False
  | _, _, _ => False

theorem badAt_iff_not_formulaAt
    (outside : List ℕ → ℕ) (heavy : ℕ → NodeRecord → Message → Prop) (light : Message → Prop)
    (layout : Shape) (path : List ℕ) (first : FirstTree) (valid : layout.validFirst first = true)
    (marks : ∀ id r y, ObservedLeaf layout first id r y → (light y ↔ ¬ heavy id r y)) :
    badAt outside light layout path first ↔ ¬ formulaAt outside heavy layout path first := by
  induction layout generalizing path first with
  | source id N N' =>
    cases first with
    | leaf r y => exact marks id r y (.here id N N' r y)
    | parent => cases valid
  | parent id N N' m children ih =>
    cases first with
    | leaf => cases valid
    | parent r k opened =>
      have size : m = k := by by_contra h; simp [Shape.validFirst,h] at valid
      subst k
      simp [Shape.validFirst] at valid
      have marksChild (j : Fin m) :
          badAt outside light (children j) (path ++ [j.val]) (opened j) ↔
            ¬ formulaAt outside heavy (children j) (path ++ [j.val]) (opened j) :=
        ih j _ _ (valid.2 j) (fun a b y leaf => marks a b y (.child id N N' children r opened j leaf))
      simp only [badAt,formulaAt,Fin.cast_eq_self]
      change (outside path < (Finset.univ.filter fun j : Fin m =>
        badAt outside light (children j) (path ++ [j.val]) (opened j)).card) ↔
        ¬ (m ≤ (Finset.univ.filter fun j : Fin m =>
          formulaAt outside heavy (children j) (path ++ [j.val]) (opened j)).card + outside path)
      simp_rw [marksChild]
      have total := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (fun j => formulaAt outside heavy (children j) (path ++ [j.val]) (opened j))
      simp only [Finset.card_univ,Fintype.card_fin] at total
      omega

/-- No first opening can be bad when the parent threshold is its arity. -/
theorem badAt_false_of_full (outside : List ℕ → ℕ) (light : Message → Prop)
    (id : ℕ) (N N' : NodeSpec) {m : ℕ} (children : Fin m → Shape) (path : List ℕ)
    (first : FirstTree) (full : m ≤ outside path) :
    ¬ badAt outside light (.parent id N N' m children) path first := by
  cases first with
  | leaf => simp [badAt]
  | parent r k opened =>
    unfold badAt
    split
    · intro many
      have bound := Finset.card_filter_le (s := (Finset.univ : Finset (Fin m)))
        (fun j => badAt outside light (children j) (path ++ [j.val]) (opened (Fin.cast ‹m = k› j)))
      simp only [Finset.card_univ,Fintype.card_fin] at bound
      omega
    · simp

private theorem observed_ofTree {layout : Shape} {first : FirstTree} {id : ℕ} {r : NodeRecord} {y : Message}
    (seen : ObservedLeaf layout first id r y) (full : HonestOpening.Tree) (same : FirstTree.ofTree full = first) :
    ∃ path x, SourceLeaf full path y x := by
  induction seen generalizing full with
  | here id N N' r y =>
    cases full with
    | leaf p q image x =>
      have image_eq : image = y := (FirstTree.leaf.inj same).2
      subst image
      exact ⟨[],x,.here p q y x⟩
    | parent => cases same
  | child id N N' children record opened j seen ih =>
    cases full with
    | leaf => cases same
    | parent p q m child =>
      change FirstTree.parent p m (fun a => FirstTree.ofTree (child a)) = _ at same
      cases same
      obtain ⟨tail,x,leaf⟩ := ih (child j) rfl
      exact ⟨j.val :: tail,x,.child _ q _ j leaf⟩

private theorem pad_injective {w u : ℕ} : Function.Injective (ThresholdParameters.pad (m := w) u) := by
  intro x y same
  apply List.ofFn_injective
  have take_pad (a : Bits w) : (ThresholdParameters.pad u a).take w = List.ofFn a := by
    simpa only [ThresholdParameters.pad,List.length_ofFn] using (List.take_left (l₁ := List.ofFn a))
  rw [← take_pad x, ← take_pad y, same]

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  {C : Circuit} (R : PublicStop.Rule) (n : ℕ)

private abbrev A := ProtocolGrid.schedule I.wire f
variable (i : Fin ((A I f).copies.count n)) (normal : (A I f).normal n = true)
  (positive : 1 ≤ n) (slack : ℕ)
private abbrev layout := SourceCompletion.shape I.wire f n normal i

/-- The strict manuscript fiber cutoff, also valid when the exponent
`n - t - slack` is negative. -/
def light (y : Message) : Prop :=
  ∃ value : Bits (d n), ThresholdParameters.pad (ThresholdParameters.inputWidth n (d n)) value = y ∧
    ((Finset.univ.filter fun x => f n x = value).card : ℝ) <
      (2 : ℝ)^n / 2^(MaskCandidates.cut I.wire f n normal i slack)

theorem light_iff_not_heavy {y : Message} {value : Bits (d n)}
    (padded : ThresholdParameters.pad (ThresholdParameters.inputWidth n (d n)) value = y)
    (id : ℕ) (r : NodeRecord) :
    light I f n i normal slack y ↔ ¬ MaskCandidates.heavyLeaf I.wire f n normal i slack id r y := by
  have mark := fun (u : Bits (d n)) (same : ThresholdParameters.pad (ThresholdParameters.inputWidth n (d n)) u = y) =>
    pad_injective (same.trans padded.symm)
  have heaviness : MaskCandidates.heavyLeaf I.wire f n normal i slack id r y ↔
      SourceHeavy.heavy (f n) (MaskCandidates.cut I.wire f n normal i slack) value := by
    constructor
    · rintro ⟨u,same,hu⟩
      rwa [mark u same] at hu
    · exact fun hu => ⟨value,padded,hu⟩
  have small : light I f n i normal slack y ↔
      ((Finset.univ.filter fun x => f n x = value).card : ℝ) <
        (2 : ℝ)^n / 2^(MaskCandidates.cut I.wire f n normal i slack) := by
    constructor
    · rintro ⟨u,same,hu⟩
      rwa [mark u same] at hu
    · exact fun hu => ⟨value,padded,hu⟩
  rw [heaviness,small,SourceHeavy.heavy,not_le,HeavyTransfer.imageMass_eq_fiber,
    div_lt_iff₀ (by positivity : (0:ℝ) < 2^n)]
  rw [div_mul_eq_mul_div,one_mul]

/-- The first opening explicitly checked before the second phase, with the
recursive bad-set predicate evaluated on its fixed images. -/
def badRoot (first : FirstTree) : Prop :=
  badAt (allowed I.wire f n normal i) (light I f n i normal slack) (layout I f n i normal) [] first

private theorem badRoot_of_checked {q : Report C (F.width n)} {first : FirstTree}
    (check : SourceMiss.checkedFirst I f R n i positive q first)
    (failed : ¬ formula I.wire f n normal i (MaskCandidates.heavyLeaf I.wire f n normal i slack) first) :
    (layout I f n i normal).validFirst first = true ∧
    first.verify ((A I f).primitives n) = true ∧ badRoot I f n i normal slack first := by
  obtain ⟨p,history,control,row,parsed,w,O,measured,value,rfl⟩ := check
  have valid : (layout I f n i normal).validFirst (FirstTree.ofTree O.tree) = true := by
    exact (checked_shape row O).1
  have verified := NativeTreeOpening.verified_first
    (((A I f).setup n).decoded_branch2 _ O.decoded).2.2.2.2.2.2
  refine ⟨valid,verified,(badAt_iff_not_formulaAt _ _ _ _ _ _ valid ?_).mpr failed⟩
  intro id r y seen
  obtain ⟨path,x,leaf⟩ := observed_ofTree seen O.tree rfl
  obtain ⟨⟨preimage,_,image⟩,_⟩ := checked_source_preimage row positive O leaf
  exact light_iff_not_heavy I f n i normal slack image.symm id r

/-- A physical threshold failure certifies a verified first opening in the
recursive bad set. The opening is the one selected by the sampled basis. -/
theorem thresholdFailure_badRoot {report : Option (Report C (F.width n))}
    (failed : SourceMiss.thresholdFailure I f R n i normal positive
      (MaskCandidates.heavyLeaf I.wire f n normal i slack) report) :
    ∃ q first, report = some q ∧ SourceMiss.checkedFirst I f R n i positive q first ∧
      (layout I f n i normal).validFirst first = true ∧
      first.verify ((A I f).primitives n) = true ∧ badRoot I f n i normal slack first := by
  obtain ⟨q,e,first,checked,bad⟩ := failed
  exact ⟨q,first,e,checked,badRoot_of_checked I f R n i normal positive slack checked bad⟩

/-- At the native endpoint `β=N`, the physical threshold failure event is empty. -/
theorem thresholdFailure_false_of_full {report : Option (Report C (F.width n))}
    (full : ProtocolGrid.rootPred F n + 1 ≤ allowed I.wire f n normal i []) :
    ¬ SourceMiss.thresholdFailure I f R n i normal positive
      (MaskCandidates.heavyLeaf I.wire f n normal i slack) report := by
  intro h
  obtain ⟨q,first,_,_,_,_,bad⟩ := thresholdFailure_badRoot I f R n i normal positive slack h
  unfold badRoot layout SourceCompletion.shape ExchangeGrammar.shapeAt ThresholdParameters.tree Shape.thresholdTree at bad
  exact badAt_false_of_full _ _ _ _ _ _ _ first full bad

/-- The first proof of a checked report is selected by the public copy
transcript, so changing its private terminal posterior cannot change the proof. -/
theorem checkedFirst_unique {q : Report C (F.width n)} {first other : FirstTree}
    (one : SourceMiss.checkedFirst I f R n i positive q first)
    (two : SourceMiss.checkedFirst I f R n i positive q other) : first = other := by
  obtain ⟨p,wireP,_,D,_,w,O,_,_,rfl⟩ := one
  obtain ⟨r,wireR,_,J,_,v,B,_,_,rfl⟩ := two
  have dp : D.transcript = q.transcript := (D.transcript_eq q.basis).symm.trans wireP
  have jp : J.transcript = q.transcript := (J.transcript_eq q.basis).symm.trans wireR
  have same : D.wire = J.wire := congrArg (fun t => (A I f).copies.readCopy n t i) (dp.trans jp.symm)
  obtain ⟨a,old,oldTree⟩ := O.first D
  obtain ⟨b,new,newTree⟩ := B.first J
  change ((A I f).setup n).recordedFirst (Row.code (A := A I f) (n := n) (i := i)) D.wire = _ at old
  rw [same] at old
  have codecs : a = b := congrArg Prod.snd (Option.some.inj (old.symm.trans new))
  rw [← oldTree, ← newTree, codecs]

/-- Opposite checked bits with one recorded second mask require distinct
second root indices on the same transcript. -/
theorem secondIndex_ne {test : OpeningTest} (D : Row (A I f) R n i test)
    {b : Bool} {w v : Message} (O : D.Checked (!b) w) (B : D.Checked b v) :
    O.secondIndex ≠ B.secondIndex := by
  have opposite := ((A I f).setup n).decoded_branch2 _ O.decoded
  have initial := ((A I f).setup n).decoded_branch2 _ B.decoded
  have masks := Option.some.inj (opposite.2.2.2.2.1.symm.trans initial.2.2.2.2.1)
  intro equal
  have eq : maskBit O.secondIndex (!b) = maskBit O.secondIndex b := by
    rw [opposite.2.2.2.2.2.1,masks,← initial.2.2.2.2.2.1,equal]
  have h := congrFun eq (0 : Fin ((A I f).inputPred n+1))
  cases b <;> cases hbit : O.secondIndex 0 <;> simp [maskBit,hbit] at h

/-- Both checked second-phase outputs share the checked bad first tree and
the same second-phase transcript, and have unequal unmasked root outputs. -/
def BadPair (q : Report C (F.width n)) : Prop :=
  ∃ p : Position C (R.protocol (A I f).copies.protocol) n,
    p.transcript = q.transcript ∧ p.control = q.control ∧
    ∃ D : Row (A I f) R n i (localTest C (R.protocol (A I f).copies.protocol) n p),
      SecondReadout.parse (A I f) R C n i p = some D ∧
      ∃ (w v : Message) (O : D.Checked (!q.initialBit) w) (B : D.Checked q.initialBit v),
        (A I f).copies.copyWitness n (C.witness q.transcript q.control q.basis) i = some w ∧
        badRoot I f n i normal slack (FirstTree.ofTree O.tree) ∧
        FirstTree.ofTree O.tree = FirstTree.ofTree B.tree ∧
        (Row.code (A := A I f) (n := n) (i := i)).secondWire O.tree =
          (Row.code (A := A I f) (n := n) (i := i)).secondWire B.tree ∧
        O.tree.secondIndex ≠ B.tree.secondIndex

theorem thresholdFailure_badPair {q : Report C (F.width n)}
    (failed : SourceMiss.thresholdFailure I f R n i normal positive
      (MaskCandidates.heavyLeaf I.wire f n normal i slack) (some q))
    (valid : Valid I f C R n i positive q) :
    BadPair I f R n i normal slack q := by
  obtain ⟨s,first,eq,checked,_,_,bad⟩ := thresholdFailure_badRoot I f R n i normal positive slack failed
  have sameReport := Option.some.inj eq
  subst s
  obtain ⟨p,history,control,D,parsed,w,v,O,B,measured,word,_,_⟩ := valid
  have checked' : SourceMiss.checkedFirst I f R n i positive q (FirstTree.ofTree O.tree) :=
    ⟨p,history,control,D,parsed,w,O,measured,word,rfl⟩
  rw [checkedFirst_unique I f R n i positive checked checked'] at bad
  have opposite := ((A I f).setup n).decoded_branch2 _ O.decoded
  have initial := ((A I f).setup n).decoded_branch2 _ B.decoded
  obtain ⟨a,old,oldTree⟩ := opposite.1
  obtain ⟨b,new,newTree⟩ := initial.1
  have codec : a = b := congrArg Prod.snd (Option.some.inj (old.symm.trans new))
  refine ⟨p,history,control,D,parsed,w,v,O,B,measured,bad,?_,opposite.2.1.trans initial.2.1.symm,?_⟩
  · rw [← oldTree,← newTree,codec]
  · rw [opposite.2.2.2.1,initial.2.2.2.1]
    exact fun h => secondIndex_ne I f R n i D O B (List.ofFn_injective h)

section Lookahead

open ProverInstruments RecorderInstrument

variable (D : PrivateStopping.Recording C)
  (L : InstrumentReflection.Implementation C) (negate : Bool)
  {Ω E : Type} [Fintype Ω] [Fintype E] (W : ℕ) [NeZero W]
  (plan : Plan Ω E (Bits (F.width n)) C.memory)
  (t : Transcript) (mask : Message) (control : C.Control) (memory : D.Memory) (ρ : State C.memory)

local notation "lookahead" => (LookaheadWitness.experiment I f D R n i normal L negate positive W
  plan t mask control memory ρ)
local notation "failedTest" => (SourceMiss.thresholdFailure I f R n i normal positive
  (MaskCandidates.heavyLeaf I.wire f n normal i slack))

/-- The actual reflected-lookahead PMF has a deterministic cover by the
bad first reveal and same-transcript two-output event. -/
theorem lookahead_badPair {z} {q : Report C (F.width n)}
    (live : (z,some q) ∈ (lookahead).support) (failed : failedTest (some q)) :
    BadPair I f R n i normal slack q :=
  thresholdFailure_badPair I f R n i normal positive slack failed
    (LookaheadWitness.successful I f D R n i normal L negate positive W plan t mask control memory ρ live)

/-- Take the same implication at the original, unconditioned PMF weights,
including aborts and failed reflections. -/
theorem lookahead_threshold_le :
    SourceMiss.mass lookahead (fun x => failedTest x.2) ≤
      SourceMiss.mass lookahead (fun x => ∃ q, x.2 = some q ∧ BadPair I f R n i normal slack q) := by
  have h := SourceMiss.mass_le_sum lookahead (fun x => failedTest x.2)
    (fun (_ : Unit) x => ∃ q, x.2 = some q ∧ BadPair I f R n i normal slack q) (by
      rintro ⟨z,report⟩ live failed
      rcases report with _ | q
      · obtain ⟨_,impossible,_,_⟩ := failed
        cases impossible
      · exact ⟨(),q,rfl,lookahead_badPair I f R n i normal positive slack D L negate W
          plan t mask control memory ρ live failed⟩)
  simpa using h

end Lookahead

end
end OwfCommit.SecondThresholdEvent
