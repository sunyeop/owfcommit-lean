import OwfCommit.Trees.ChildLaw

/-! Read the source inputs of every selected subtree from the sender's
serialized tape. Their joint law is uniform, including after the unused
grid suffix and all the independent node seeds have been discarded. -/
namespace OwfCommit.MembershipTape
open NativeHonestTree ThresholdParameters NativeRootHiding
open scoped Classical BigOperators ENNReal
noncomputable section

theorem tuple_map {X Y : Type} (g : X → Y) (m : ℕ) (u : Fin m → PMF X) :
    (sampleTuple m u).map (fun xs i => g (xs i)) =
      sampleTuple m (fun i => (u i).map g) := by
  induction m with
  | zero =>
    change (PMF.pure (α := Fin 0 → X) Fin.elim0).map _ = _
    rw [PMF.pure_map]
    exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ m ih =>
    simp only [sampleTuple, PMF.map_bind, PMF.bind_map, ← ih, PMF.map_comp]
    congr 1
    funext h
    congr 1
    funext t
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

theorem tuple_uniform {X : Type} [Fintype X] [Nonempty X] (m : ℕ) :
    sampleTuple m (fun _ => PMF.uniformOfFintype X) = PMF.uniformOfFintype (Fin m → X) := by
  induction m with
  | zero => ext x; simp [sampleTuple, PMF.pure_apply, PMF.uniformOfFintype_apply, Subsingleton.elim Fin.elim0 x]
  | succ m ih =>
    let e := Fin.consEquiv (fun _ : Fin (m+1) => X)
    rw [← PermutationDecoder.map_uniform e, NativeTape.Reader.uniform_pair, PMF.map_bind]
    simp only [sampleTuple, ih, PMF.map_comp]
    rfl

def children {Y : Type} (N : ℕ) (fallback : Y) (read : TwoPhaseTape → Y) :
    TwoPhaseTape → Fin N → Y
  | .source .. => fun _ => fallback
  | .parent _ _ _ a ch => if h : N = a then fun i => read (ch (Fin.cast h i)) else fun _ => fallback

theorem children_law {n : ℕ} (code : Bits n → Message) {Y : Type} [Fintype Y] [Nonempty Y]
    (read : TwoPhaseTape → Y) (fallback : Y) (N id : ℕ) (p q : NodeSpec) (ch : Fin N → Shape)
    (h : ∀ i, ((ch i).sample code).map read = PMF.uniformOfFintype Y) :
    ((Shape.parent id p q N ch).sample code).map (children N fallback read) =
      PMF.uniformOfFintype (Fin N → Y) := by
  simp only [Shape.sample, PMF.map_bind, PMF.map_comp, Function.comp_def, children, Fin.cast_refl]
  change ((sampleTuple N _).bind fun xs =>
    (sampleSeed p).bind fun _ => (sampleSeed q).map (Function.const _ (fun i => read (xs i)))) = _
  simp only [PMF.map_const, PMF.bind_const]
  change (sampleTuple N (fun i => (ch i).sample code)).map (fun xs i => read (xs i)) = _
  rw [tuple_map]
  simpa only [h] using tuple_uniform (X := Y) N

def sourceInput (n : ℕ) : TwoPhaseTape → Bits n
  | .source _ w _ _ => (InteractiveHashing.decodeBits n (w.take n)).getD (fun _ => false)
  | .parent .. => fun _ => false

theorem sourceInput_pad {n u id : ℕ} (x : Bits n) (p q : NodeTape) :
    sourceInput n (.source id (pad u x) p q) = x := by
  have take : (pad u x).take n = List.ofFn x := by
    simpa only [pad, List.length_ofFn] using List.take_left (l₁ := List.ofFn x)
      (l₂ := List.replicate (u-n) false)
  simp [sourceInput, take]

structure Reading (n d : ℕ) (s : Overlap.Level) (height : ℕ) where
  fallback : s.Carrier
  read : TwoPhaseTape → s.Carrier
  law : ∀ (w : ℕ → NodeSpec × NodeSpec) (id : ℕ),
    ((Shape.regular w height id).sample (pad (m := n) (inputWidth n d))).map read =
      @PMF.uniformOfFintype s.Carrier _ ⟨fallback⟩

def base {n d : ℕ} (f : Bits n → Bits d) (bucket : ℕ) :
    Reading n d (Overlap.sourceLevel f bucket) 0 where
  fallback := fun _ => false
  read := sourceInput n
  law w id := by
    change ((Shape.regular w 0 id).sample (pad (m := n) (inputWidth n d))).map (sourceInput n) = PMF.uniformOfFintype (Bits n)
    simp only [Shape.regular, Shape.sample, PMF.map_bind, PMF.map_comp, Function.comp_def, sourceInput_pad]
    change ((PMF.uniformOfFintype (Bits n)).bind fun x =>
      (sampleSeed _).bind fun _ => (sampleSeed _).map (Function.const _ x)) = _
    simp only [PMF.map_const, PMF.bind_const, PMF.bind_pure]

def Reading.parent {n d h s} (R : Reading n d s h) (j : Fin 7) : Reading n d (s.parent j) (h+1) where
  fallback := fun _ => R.fallback
  read := children 7 R.fallback R.read
  law w id := by
    let : Nonempty s.Carrier := ⟨R.fallback⟩
    apply children_law
    exact fun i => R.law w _

def Reading.reheight {n d s h h'} (eq : h = h') (R : Reading n d s h) : Reading n d s h' :=
  eq ▸ R

@[simp] theorem Reading.read_reheight {n d s h h'} (eq : h = h') (R : Reading n d s h) :
    (R.reheight eq).read = R.read := by subst h'; rfl

@[simp] theorem Reading.fallback_reheight {n d s h h'} (eq : h = h') (R : Reading n d s h) :
    (R.reheight eq).fallback = R.fallback := by subst h'; rfl

def Reading.follow {n d} {s : Overlap.Level} {h : ℕ} (R : Reading n d s h) :
    (js : List (Fin 7)) → Reading n d (s.follow js) (h+js.length)
  | [] => R
  | j::js =>
    ((R.parent j).follow js).reheight (by simp only [List.length_cons, Nat.add_succ, Nat.succ_add])

def selectedReading {n d : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n)) :
    Reading n d (lastLevel A) (depth n) :=
  ((base f A.bucket).follow A.thresholds).reheight (by simp only [Nat.zero_add, A.length_eq])

private theorem senderTree_law {H : HonestOpening.Primitives} {input sender : ℕ}
    (S : TwoPhaseCommitment.CopySetup H input) :
    (PMF.uniformOfFintype (Bits (S.senderCoins sender))).map S.senderTreeTape =
      PMF.uniformOfFintype (Bits sender) := by
  change (PMF.uniformOfFintype _).map ((Prod.snd ∘ Prod.snd) ∘ S.senderTapeEquiv) = _
  rw [← PMF.map_comp, ToeplitzMask.senderTape_law, NativeTape.Reader.uniform_pair,
    PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]
  change ((PMF.uniformOfFintype (Bits (input+1))).bind fun _ =>
    (PMF.uniformOfFintype (Bits S.seedWidth × Bits sender)).map Prod.snd) = _
  rw [PMF.bind_const, NativeTape.Reader.uniform_pair, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, PMF.bind_const]
  exact PMF.map_id _

section Scheduled
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F)
  (f : FunctionFamily d) {n : ℕ} (normal : output n 0 < n) (A : TreeThresholds (f n) (depth n))

private abbrev sched := ProtocolGrid.schedule K f

private abbrev childCount := (sched K f).inputPred n + 1

private abbrev selectedShape := ThresholdParameters.tree (d n) (selected A (childCount K f (n := n)))
  normal (Nat.zero_lt_succ _)

private abbrev honestReader := NativeTape.Reader.sender (pad (m := n) (inputWidth n (d n)))
  (selectedShape K f normal A) (childCount K f (n := n))

private theorem prefixFit : (honestReader K f normal A).width ≤ (sched K f).treeSender n := by
  rw [ProtocolGrid.senderMax_eq K f n normal]
  exact ProtocolGrid.senderWidth_le (d n) _ normal (selected A _)

/-- Decode all three outputs of the selected tree sender's reader. -/
def nativeCoins (s : Bits (((sched K f).setup n).senderCoins ((sched K f).treeSender n))) :
    TwoPhaseTape × Bits (childCount K f (n := n)) × Bits (childCount K f (n := n)) :=
  (honestReader K f normal A).read
    (ProtocolGrid.prefixBits (prefixFit K f normal A) (((sched K f).setup n).senderTreeTape s))

/-- The native tape used by the selected grid variant, after the copy setup
and the fixed-width grid have read their respective prefixes. -/
def nativeTape (s : Bits (((sched K f).setup n).senderCoins ((sched K f).treeSender n))) :
    TwoPhaseTape :=
  (nativeCoins K f normal A s).1

theorem nativeTape_law :
    (PMF.uniformOfFintype _).map (nativeTape K f normal A) =
      (selectedShape K f normal A).sample (pad (m := n) (inputWidth n (d n))) := by
  let S := (sched K f).setup n
  let pref := ProtocolGrid.prefixBits (prefixFit K f normal A)
  let R := honestReader K f normal A
  change (PMF.uniformOfFintype _).map (((Prod.fst ∘ R.read) ∘ pref) ∘ S.senderTreeTape) = _
  rw [← PMF.map_comp, senderTree_law, ← PMF.map_comp, ProtocolGrid.prefix_uniform, ← PMF.map_comp]
  change R.law.map Prod.fst = _
  rw [NativeTape.Reader.sender_law, PMF.map_bind]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  change (((selectedShape K f normal A).sample (pad (m := n) (inputWidth n (d n)))).bind fun t =>
    (PMF.uniformOfFintype (Bits (childCount K f (n := n)))).bind fun _ =>
    (PMF.uniformOfFintype (Bits (childCount K f (n := n)))).map (Function.const _ t)) = _
  simp only [PMF.map_const, PMF.bind_const, PMF.bind_pure]

/-- The complete parsed sender tape keeps both fallback strings independent
of the shift, the mask seed, and all coins used by the tree. -/
theorem sender_law :
    let S := (sched K f).setup n
    let N := childCount K f (n := n)
    let tree := (selectedShape K f normal A).sample (pad (m := n) (inputWidth n (d n)))
    (PMF.uniformOfFintype _).map (fun s => (S.sigma s, S.seed s, nativeCoins K f normal A s)) =
      (PMF.uniformOfFintype (Bits N)).bind fun σ =>
        (PMF.uniformOfFintype (Bits S.seedWidth)).bind fun seed =>
          tree.bind fun t => (PMF.uniformOfFintype (Bits N)).bind fun first =>
            (PMF.uniformOfFintype (Bits N)).map fun second => (σ, seed, t, first, second) := by
  let S := (sched K f).setup n
  let pref := ProtocolGrid.prefixBits (prefixFit K f normal A)
  let R := honestReader K f normal A
  let unpack := fun a : Bits (childCount K f (n := n)) × Bits S.seedWidth × Bits ((sched K f).treeSender n) =>
    (a.1, a.2.1, R.read (pref a.2.2))
  change (PMF.uniformOfFintype _).map (unpack ∘ S.senderTapeEquiv) = _
  rw [← PMF.map_comp, ToeplitzMask.senderTape_law, NativeTape.Reader.uniform_pair, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, unpack]
  rw [NativeTape.Reader.uniform_pair (A := Bits S.seedWidth)]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  apply congrArg
  funext σ
  apply congrArg
  funext seed
  change ((PMF.uniformOfFintype _).map (((fun z => (σ,seed,z)) ∘ R.read) ∘ pref)) = _
  rw [← PMF.map_comp, ProtocolGrid.prefix_uniform, ← PMF.map_comp]
  change R.law.map _ = _
  rw [NativeTape.Reader.sender_law, PMF.map_bind]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]

def readChildren (s : Bits (((sched K f).setup n).senderCoins ((sched K f).treeSender n))) :
    Fin (childCount K f (n := n)) → (lastLevel A).Carrier :=
  children _ (selectedReading A).fallback (selectedReading A).read (nativeTape K f normal A s)

theorem readChildren_law :
    (PMF.uniformOfFintype _).map (readChildren K f normal A) =
      PMF.uniformOfFintype (Fin (childCount K f (n := n)) → (lastLevel A).Carrier) := by
  change (PMF.uniformOfFintype _).map ((children _ _ _) ∘ nativeTape K f normal A) = _
  rw [← PMF.map_comp, nativeTape_law]
  apply children_law
  exact fun i => (selectedReading A).law _ _

/-- Both membership predicates are evaluated on the *same* tuple of
source inputs as the honest tree. Independence here is across children. -/
def pattern (second : Bool) (s : Bits (((sched K f).setup n).senderCoins ((sched K f).treeSender n))) :
    Fin (childCount K f (n := n)) → Bool :=
  fun i => ChildLaw.mark A second (readChildren K f normal A s i)

theorem uniform_joint {Ω Y : Type} [Fintype Ω] [Nonempty Ω] [Fintype Y] [Nonempty Y]
    (read : Ω → Y) (hr : (PMF.uniformOfFintype _).map read = PMF.uniformOfFintype Y) (y : Y) :
    (∑ s, if read s = y then (Fintype.card Ω : ℝ)⁻¹ else 0) = (Fintype.card Y : ℝ)⁻¹ := by
  classical
  have hh := congrArg (fun p : PMF Y => (p y).toReal) hr
  simp only [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply] at hh
  rw [ENNReal.toReal_sum (fun a _ => by split_ifs <;> simp)] at hh
  simpa [eq_comm, apply_ite ENNReal.toReal] using hh

theorem pattern_law (second : Bool) (b : Fin (childCount K f (n := n)) → Bool) :
    SharedHiding.mean (fun s => if pattern K f normal A second s = b then (1 : ℝ) else 0) =
      patternWeight (ChildLaw.marginal A second) b := by
  let X := (lastLevel A).Carrier
  let U := PMF.uniformOfFintype X
  let bit := ChildLaw.mark A second
  let T := ChildTapes.iid (childCount K f (n := n)) U bit
  have coin : ChildTapes.iidCoin U bit = ChildLaw.marginal A second := by
    apply Subtype.ext
    change (∑ x, if bit x then (U x).toReal else 0) =
      (ChildLaw.marginal A second : ℝ)
    have hm : (ChildLaw.marginal A second : ℝ) = Overlap.childMass (lastLevel A).weight bit := by
      cases second <;> rfl
    rw [hm]
    simp [Overlap.childMass, U, X, PMF.uniformOfFintype_apply]
    exact Finset.sum_congr rfl (fun x _ => by rw [ChildLaw.flat A x])
  rw [← coin]
  apply ChildLaw.read_pattern T (readChildren K f normal A)
  intro x
  have hu := uniform_joint _ (readChildren_law K f normal A) x
  calc
    _ = (Fintype.card (Fin (childCount K f (n := n)) → X) : ℝ)⁻¹ := by
      refine Eq.trans (Finset.sum_congr rfl (fun s _ => ?_)) hu
      by_cases h : readChildren K f normal A s = x <;> simp [h]
    _ = _ := by simp [T, ChildTapes.iid, U, X, PMF.uniformOfFintype_apply]

end Scheduled
end
end OwfCommit.MembershipTape
