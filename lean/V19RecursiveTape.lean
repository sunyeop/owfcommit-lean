import V19MembershipTape
import V19RecursiveHiding

/-! Recover the complete first-phase recursive tapes from the native sender. -/
namespace OwfCommit.V19RecursiveTape

open NativeHonestTree V19Parameters V19RecursiveHiding
open scoped BigOperators Classical ENNReal
noncomputable section

variable {n d : ℕ} {f : Bits n → Bits d}
variable (A : TreeThresholds f (depth n)) (roots : ℕ) (normal : output n 0 < n)

set_option allowUnsafeReducibility true in
attribute [local reducible] V19RecursiveHiding.Tape

def firstSpec : ℕ → NodeSpec
  | 0 => V19SourceHiding.source A roots normal false
  | l+1 => internal n l (thresholdAt A l) false

theorem firstSpec_selected (l : ℕ) (inRange : l ≤ depth n) :
    (widths d (selected A roots) normal l).1 = firstSpec A roots normal l := by
  cases l with
  | zero => rfl
  | succ l =>
    have below : l < depth n := inRange
    simp only [widths, firstSpec, below, dite_true, thresholdAt_selected A roots below]

def fallback : (l : ℕ) → Tape A roots normal l
  | 0 => (fun _ => false, fun _ => false)
  | l+1 => (fun _ => fallback l, fun _ => false)

private instance (l : ℕ) : Nonempty (Tape A roots normal l) := ⟨fallback A roots normal l⟩

private def seedRead (N : NodeSpec) (p : NodeTape) : Bits N.seedWidth :=
  if h : p.spec.seedWidth = N.seedWidth then h ▸ p.seed else fun _ => false

@[simp] private theorem seedRead_self (N : NodeSpec) (g : Bits N.seedWidth) : seedRead N ⟨N,g⟩ = g := by
  simp [seedRead]

private def firstSeed (N : NodeSpec) : TwoPhaseTape → Bits N.seedWidth
  | .source _ _ p _ => seedRead N p
  | .parent _ p _ _ _ => seedRead N p

/-- Read the original secret at every source and the native first seed
at every node. The reader has a finite default outside the selected shape. -/
def read : (l : ℕ) → TwoPhaseTape → Tape A roots normal l
  | 0, t => (V19MembershipTape.sourceInput n t, firstSeed (firstSpec A roots normal 0) t)
  | l+1, t => (V19MembershipTape.children 7 (fallback A roots normal l) (read l) t,
    firstSeed (firstSpec A roots normal (l+1)) t)

theorem read_source_padded (id : ℕ) (x : Bits n)
    (seed : Bits (firstSpec A roots normal 0).seedWidth) (second : NodeTape) :
    read A roots normal 0 (.source id (pad (inputWidth n d) x) ⟨firstSpec A roots normal 0,seed⟩ second) =
      (x,seed) := by
  simp [read, V19MembershipTape.sourceInput_pad, firstSeed]
  rfl

theorem read_parent_seeds (l id : ℕ) (seed : Bits (firstSpec A roots normal (l+1)).seedWidth)
    (second : NodeTape) (child : Fin 7 → TwoPhaseTape) :
    read A roots normal (l+1) (.parent id ⟨firstSpec A roots normal (l+1),seed⟩ second 7 child) =
      (fun i => read A roots normal l (child i), seed) := by
  simp [read, V19MembershipTape.children, firstSeed]
  rfl

private theorem seed_law (P N : NodeSpec) (same : P = N) :
    (sampleSeed P).map (seedRead N) = PMF.uniformOfFintype (Bits N.seedWidth) := by
  subst P
  simp only [sampleSeed, PMF.map_comp, Function.comp_def, seedRead_self]
  exact PMF.map_id _

private theorem map_pair {S T U V : Type} (p : PMF S) (q : PMF T) (left : S → U) (right : T → V) :
    (p.bind fun x => q.map (fun y => (left x,right y))) =
      (p.map left).bind (fun x => (q.map right).map (fun y => (x,y))) := by
  simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]

/-- The actual subtree sampler is uniform on all original source inputs
and first seeds retained by the recursive tape type. -/
theorem read_law (w : ℕ → NodeSpec × NodeSpec) (level id : ℕ)
    (spec : ∀ j ≤ level, (w j).1 = firstSpec A roots normal j) :
    ((Shape.regular w level id).sample (pad (m := n) (inputWidth n d))).map (read A roots normal level) =
      PMF.uniformOfFintype (Tape A roots normal level) := by
  induction level generalizing id with
  | zero =>
    simp only [Shape.regular, Shape.sample, PMF.map_bind, PMF.map_comp, Function.comp_def, read,
      V19MembershipTape.sourceInput_pad, firstSeed]
    change ((PMF.uniformOfFintype (Bits n)).bind fun x =>
      (sampleSeed (w 0).1).bind fun p => (sampleSeed (w 0).2).map
        (Function.const _ (x,seedRead (firstSpec A roots normal 0) p))) = _
    simp only [PMF.map_const]
    change ((PMF.uniformOfFintype (Bits n)).bind fun x =>
      (sampleSeed (w 0).1).map (fun p => (x,seedRead (firstSpec A roots normal 0) p))) =
      PMF.uniformOfFintype (Bits n × Bits (firstSpec A roots normal 0).seedWidth)
    rw [map_pair (left := fun x => x)]
    have same : (PMF.uniformOfFintype (Bits n)).map (fun x => x) = PMF.uniformOfFintype (Bits n) := PMF.map_id _
    rw [same, seed_law _ _ (spec 0 le_rfl)]
    exact NativeTape.Reader.uniform_pair.symm
  | succ l ih =>
    simp only [Shape.regular, Shape.sample, PMF.map_bind, PMF.map_comp, Function.comp_def, read,
      V19MembershipTape.children, Fin.cast_refl, firstSeed]
    let p := sampleTuple 7 (fun i => (Shape.regular w l (id+1+i.val*subtreeSize l)).sample
      (pad (m := n) (inputWidth n d)))
    let childRead := fun xs : Fin 7 → TwoPhaseTape => fun i => read A roots normal l (xs i)
    change (p.bind fun x => (sampleSeed (w (l+1)).1).bind fun g =>
      (sampleSeed (w (l+1)).2).map (Function.const _ (childRead x, seedRead (firstSpec A roots normal (l+1)) g))) = _
    simp only [PMF.map_const]
    change (p.bind fun x => (sampleSeed (w (l+1)).1).map (fun g =>
      (childRead x,seedRead (firstSpec A roots normal (l+1)) g))) =
      PMF.uniformOfFintype ((Fin 7 → Tape A roots normal l) × Bits (firstSpec A roots normal (l+1)).seedWidth)
    rw [map_pair (left := childRead), seed_law _ _ (spec (l+1) le_rfl)]
    have children : p.map childRead = PMF.uniformOfFintype (Fin 7 → Tape A roots normal l) := by
      unfold p childRead
      rw [V19MembershipTape.tuple_map]
      simp_rw [ih _ (fun j hj => spec j (hj.trans (Nat.le_succ _)))]
      exact V19MembershipTape.tuple_uniform _
    rw [children]
    exact NativeTape.Reader.uniform_pair.symm

/-- Every complete recursive tape has the reciprocal cardinality weight
under the exact product law used by the first-phase proof. -/
theorem baseLaw_uniform (l : ℕ) (x : Tape A roots normal l) :
    baseLaw A roots normal l x = (Fintype.card (Tape A roots normal l) : ℝ)⁻¹ := by
  induction l with
  | zero =>
    change (1/(2 : ℝ)^n) / Fintype.card (Bits (firstSpec A roots normal 0).seedWidth) =
      (Fintype.card (Bits n × Bits (firstSpec A roots normal 0).seedWidth) : ℝ)⁻¹
    have card : Fintype.card (Bits n) = 2^n := by simp [Bits]
    rw [Fintype.card_prod, card, Nat.cast_mul, Nat.cast_pow]
    simp [div_eq_mul_inv, mul_comm]
  | succ l ih =>
    change (∏ i : Fin 7, baseLaw A roots normal l (x.1 i)) /
        Fintype.card (Bits (firstSpec A roots normal (l+1)).seedWidth) =
      (Fintype.card ((Fin 7 → Tape A roots normal l) × Bits (firstSpec A roots normal (l+1)).seedWidth) : ℝ)⁻¹
    rw [Fintype.card_prod, Fintype.card_fun]
    simp [ih, div_eq_mul_inv, mul_comm]

section Native

variable {D : ℕ → ℕ} {F : NativeTargetHash.Family} (K : V19Grid.KeyWire F)
  (family : FunctionFamily D) {n : ℕ} (normal : output n 0 < n) (A : TreeThresholds (family n) (depth n))

abbrev rootCount := (V19Grid.schedule K family).inputPred n + 1

abbrev SenderTape := Bits (((V19Grid.schedule K family).setup n).senderCoins ((V19Grid.schedule K family).treeSender n))

/-- Read the complete first-phase tape of every root child directly from
the actual native sender tape for the selected grid entry. -/
def readChildren (s : SenderTape K family (n := n)) :
    Fin (rootCount K family (n := n)) → Tape A (rootCount K family (n := n)) normal (depth n) :=
  V19MembershipTape.children _ (fallback A _ normal _) (read A _ normal _) (V19MembershipTape.nativeTape K family normal A s)

theorem readChildren_law : (PMF.uniformOfFintype _).map (readChildren K family normal A) =
    PMF.uniformOfFintype (Fin (rootCount K family (n := n)) → Tape A (rootCount K family (n := n)) normal (depth n)) := by
  change (PMF.uniformOfFintype _).map ((V19MembershipTape.children _ _ _) ∘ V19MembershipTape.nativeTape K family normal A) = _
  rw [← PMF.map_comp, V19MembershipTape.nativeTape_law]
  apply V19MembershipTape.children_law
  intro i
  apply read_law
  intro j below
  exact firstSpec_selected A _ normal j below

/-- Under the original uniformly sampled packed sender tape, the entire
tuple of root children has the product law used by the recursive proof. -/
theorem readChildren_joint (x : Fin (rootCount K family (n := n)) →
    Tape A (rootCount K family (n := n)) normal (depth n)) :
    (∑ s : SenderTape K family (n := n), if readChildren K family normal A s = x then
        (Fintype.card (SenderTape K family (n := n)) : ℝ)⁻¹ else 0) =
      ∏ i, baseLaw A (rootCount K family (n := n)) normal (depth n) (x i) := by
  let Y := Fin (rootCount K family (n := n)) → Tape A (rootCount K family (n := n)) normal (depth n)
  have uniform := V19MembershipTape.uniform_joint _ (readChildren_law K family normal A) x
  calc
    _ = (Fintype.card Y : ℝ)⁻¹ := by
      refine (Finset.sum_congr rfl fun s _ => ?_).trans uniform
      by_cases h : readChildren K family normal A s = x <;> simp [h]
    _ = _ := by simp [Y, baseLaw_uniform]

private abbrev rootN := V19RootReplay.phaseSpec (N := rootCount K family (n := n)) (Nat.zero_lt_succ _) A false

def rootSeed (s : SenderTape K family (n := n)) : Bits (rootN K family A).seedWidth :=
  firstSeed (rootN K family A) (V19MembershipTape.nativeTape K family normal A s)

theorem rootSeed_of_parent (s : SenderTape K family (n := n))
    (seed : Bits (rootN K family A).seedWidth) (q : NodeTape) (ch : Fin (rootCount K family (n := n)) → TwoPhaseTape)
    (eq : V19MembershipTape.nativeTape K family normal A s = .parent 0 ⟨rootN K family A,seed⟩ q _ ch) :
    rootSeed K family normal A s = seed := by simp [rootSeed,eq,firstSeed]

/-- The seed used by the root is independent of all first-phase child tapes,
including the internal seeds of those children. -/
theorem children_seed_law :
    (PMF.uniformOfFintype _).map (fun s => (readChildren K family normal A s, rootSeed K family normal A s)) =
      PMF.uniformOfFintype ((Fin (rootCount K family (n := n)) → Tape A _ normal (depth n)) ×
        Bits (rootN K family A).seedWidth) := by
  let N := rootCount K family (n := n)
  let W := widths (D n) (selected A N) normal
  let C := (fun xs : Fin N → TwoPhaseTape => fun i => read A N normal (depth n) (xs i))
  let root := rootN K family A
  let readBoth := fun t : TwoPhaseTape =>
    (V19MembershipTape.children N (fallback A N normal (depth n)) (read A N normal (depth n)) t,firstSeed root t)
  change (PMF.uniformOfFintype _).map (readBoth ∘ V19MembershipTape.nativeTape K family normal A) = _
  rw [← PMF.map_comp, V19MembershipTape.nativeTape_law]
  let P := sampleTuple N fun i => (Shape.regular W (depth n) (1+i.val*subtreeSize (depth n))).sample
    (pad (m := n) (inputWidth n (D n)))
  let R := rootSpec n N (selected A N).2.2 (Nat.zero_lt_succ _) false
  let B := rootSpec n N (selected A N).2.2 (Nat.zero_lt_succ _) true
  change (P.bind (fun x => (sampleSeed R).bind fun p => (sampleSeed B).map fun q =>
    TwoPhaseTape.parent 0 p q N x)).map readBoth = _
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, readBoth, V19MembershipTape.children, firstSeed,
    Fin.cast_refl]
  change (P.bind fun x => (sampleSeed R).bind fun p => (sampleSeed B).map (Function.const _ (C x,seedRead root p))) = _
  simp only [PMF.map_const]
  change (P.bind fun x => (sampleSeed R).map (fun p => (C x,seedRead root p))) = _
  rw [map_pair, seed_law R root (V19RootReplay.phaseSpec_eq _ A false).symm]
  have kids : P.map C = PMF.uniformOfFintype _ := by
    unfold P C
    rw [V19MembershipTape.tuple_map]
    simp_rw [read_law A N normal W (depth n) _ (firstSpec_selected A N normal)]
    exact V19MembershipTape.tuple_uniform _
  rw [kids]
  exact NativeTape.Reader.uniform_pair.symm

end Native
end
end OwfCommit.V19RecursiveTape
