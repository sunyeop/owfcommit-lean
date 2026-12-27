import OwfCommit.Binding.CompilerHistories
import OwfCommit.Recording.RecorderArgument
import OwfCommit.Hashing.NativeTargetHash

/-!
# Coupling the compiler with a stopped root trial

Agreement on reachable inputs suffices to identify the two target experiments. The coupling
matches a positive reflected outcome in the second phase with a fresh root observation. The
saved list contains every earlier successful observation.
-/
namespace OwfCommit.CompilerTarget
open RecorderArgument RecorderMarginals RecordingCoverage HonestOpening TwoPhaseCommitment
open scoped Classical ENNReal
noncomputable section

/-- The copy and saved list position are sampled uniformly. The prefix law
and the target recorded at the selected position determine reachability. -/
theorem Program.mem_support_first_iff {X Key : Type} {hash : Key → X → Message}
    {C W : ℕ} [NeZero C] [NeZero W] (P : Program hash C W) {a : X} {m : P.Memory} :
    (a,m) ∈ P.first.support ↔ a = P.target m ∧ m.2.1 ∈ (P.prefixLaw m.1).support := by
  constructor
  · intro reachable
    obtain ⟨i,_,hi⟩ := (PMF.mem_support_bind_iff _ _ _).mp reachable
    obtain ⟨p,prefixSupported,hp⟩ := (PMF.mem_support_bind_iff _ _ _).mp hi
    obtain ⟨l,_,same⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    change (P.target (i,p,l),(i,p,l)) = (a,m) at same
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    exact ⟨rfl,prefixSupported⟩
  · rintro ⟨rfl,prefixSupported⟩
    rcases m with ⟨i,p,l⟩
    refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨i,by simp,?_⟩
    refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨p,prefixSupported,?_⟩
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨l,by simp,rfl⟩

theorem Program.target_of_mem_support_first {X Key : Type} {hash : Key → X → Message}
    {C W : ℕ} [NeZero C] [NeZero W] (P : Program hash C W) {a : X} {m : P.Memory}
    (reachable : (a,m) ∈ P.first.support) : a = P.target m :=
  (P.mem_support_first_iff.mp reachable).1

private theorem bind_eq_on_support {X Y : Type} (p : PMF X) {f g : X → PMF Y}
    (agree : ∀ x ∈ p.support, f x = g x) : p.bind f = p.bind g := by
  calc
    _ = p.bindOnSupport (fun x _ => f x) := (PMF.bindOnSupport_eq_bind p f).symm
    _ = p.bindOnSupport (fun x _ => g x) := by
      congr 1
      exact funext fun x => funext (agree x)
    _ = _ := PMF.bindOnSupport_eq_bind p g

/-- A fixed two-stage attack implements the compiler's feasible target and
memory pairs and the continuation for keys drawn by the target game. -/
structure Stages (H : TargetHashGame) (A : H.Attack) (n C W : ℕ) [NeZero C] [NeZero W]
    (P : Program (H.hash n) C W) where
  save : P.Memory → H.Memory A n
  first : H.first A n = P.first.map (fun am => (am.1,save am.2))
  second : ∀ k m, k ∈ (H.keygen n).support → (P.target m,m) ∈ P.first.support →
    H.second A n k (P.target m) (save m) = P.second k (P.target m) m

namespace Stages

variable {H : TargetHashGame} {A : H.Attack} {n C W : ℕ} [NeZero C] [NeZero W]
  {P : Program (H.hash n) C W}

/-- Total agreement of the post-key programs implies agreement on the
states they can actually receive. -/
def ofTotal (save : P.Memory → H.Memory A n)
    (first : H.first A n = P.first.map (fun am => (am.1,save am.2)))
    (second : ∀ k a m, H.second A n k a (save m) = P.second k a m) : Stages H A n C W P where
  save := save
  first := first
  second k m _ _ := second k (P.target m) m

theorem second_of_support (D : Stages H A n C W P) {k : H.Key n} {a : Bits (H.width n)}
    {m : P.Memory} (key : k ∈ (H.keygen n).support) (reachable : (a,m) ∈ P.first.support) :
    H.second A n k a (D.save m) = P.second k a m := by
  have agrees := P.target_of_mem_support_first reachable
  subst a
  exact D.second k m key reachable

theorem game (D : Stages H A n C W P) :
    H.experiment A n = P.game (H.keygen n) := by
  unfold TargetHashGame.experiment Program.game
  rw [D.first, PMF.bind_map]
  apply bind_eq_on_support
  rintro ⟨a,m⟩ reachable
  apply bind_eq_on_support
  intro k supported
  simp only [D.second_of_support supported reachable]
  congr 1
  funext o
  cases o <;> rfl

end Stages

namespace Stages

variable {F : NativeTargetHash.Family} {A : F.Attack} {n C W : ℕ} [NeZero C] [NeZero W]
  {P : Program (F.shiftedHash n) C W}

/-- Build the compiler interface from the actual native block-level attack.
The first stage saves an unpacked target. The second uses the base key and
the sampled shift, and its response is unpacked in the native block order. -/
def ofNative (save : P.Memory → F.Memory A n)
    (first : F.first A n = P.first.map (fun am => (NativeTargetHash.pack.symm am.1,save am.2)))
    (second : ∀ (K : F.Key n) (shift : Bits (F.input n)) (m : P.Memory),
      K ∈ (F.keygen n).support → (P.target m,m) ∈ P.first.support →
      F.second A n K shift (NativeTargetHash.pack.symm (P.target m)) (save m) =
        (P.second (K,shift) (P.target m) m).map (Option.map NativeTargetHash.pack.symm)) :
    Stages F.targetHashGame A n C W P where
  save := save
  first := by
    change (F.first A n).map _ = _
    rw [first, PMF.map_comp]
    simp [Function.comp_def]
    rfl
  second := by
    rintro ⟨K,shift⟩ m supported reachable
    have key : K ∈ (F.keygen n).support := by
      change (K,shift) ∈ ((F.keygen n).bind fun J =>
        (PMF.uniformOfFintype (Bits (F.input n))).map (J, ·)).support at supported
      obtain ⟨J,hJ,hShift⟩ := (PMF.mem_support_bind_iff _ _ _).mp supported
      obtain ⟨s,_,equal⟩ := (PMF.mem_support_map_iff _ _ _).mp hShift
      have same : J = K := congrArg Prod.fst equal
      exact same ▸ hJ
    change (F.second A n K shift (NativeTargetHash.pack.symm (P.target m)) (save m)).map
      (Option.map NativeTargetHash.pack) = _
    rw [second K shift m key reachable, PMF.map_comp]
    have roundTrip : Option.map NativeTargetHash.pack ∘ Option.map NativeTargetHash.pack.symm =
        (id : Option (Bits (F.width n)) → Option (Bits (F.width n))) := by
      funext word
      cases word <;> simp
    rw [roundTrip, PMF.map_id]
    rfl

end Stages

theorem second_string {H : Primitives} {n r₁ r₂ s r : ℕ} (S : CopySetup H n)
    (T : TreeCode H n r₁ r₂ s r) {t : Transcript} {head : CopySetup.Header n S.keyWidth}
    (hdr : S.parseHeader (r₁ := r₁) t = some head) (phase : head.second = true)
    {w : Message} {c : Copy n} (hc : (S.copyCode T).decode t w = some c) :
    ∃ x f, S.recordedFirst T t = some (x,f) ∧
      H.targetHash (List.ofFn head.key) (List.ofFn x) = head.hash := by
  cases c with
  | branch1 b k s' x y p =>
    obtain ⟨hd,sd,parsed,hphase,_⟩ := S.decoded_branch1 T hc
    obtain rfl := Option.some.inj (parsed.symm.trans hdr)
    simp [phase] at hphase
  | branch2 b k x v₁ v₂ p₁ p₂ y tree =>
    obtain ⟨⟨f,hf,_⟩,_⟩ := S.decoded_branch2 T hc
    obtain ⟨hd,parsed,_,_,_,_,_,hash⟩ := S.recordedFirst_fields T hf
    obtain rfl := Option.some.inj (parsed.symm.trans hdr)
    exact ⟨x,f,hf,hash⟩

namespace Program

variable {n C W : ℕ} {Key : Type} [Fintype Key] {hash : Key → Bits n → Message}
    {P : Program hash C W} {M : Machines} {E : Execution M} [NeZero W]

abbrev Window (M : Machines) (W : ℕ) := Fin W × M.Path W

/-- A coupling of the reflected branch-two measurement and the same
stopped root trial. Forcing the branch can include additional paths.
At a positive entry the joint readout returns one word and the previous
records appear in the saved list. Marginals are on individual paths. -/
structure TrialCoupling (P : Program hash C W) (keys : PMF Key) (E : Execution M) where
  joint : (Fin C × P.Path) → Window M W → ℝ
  positive : ∀ u v, 0 ≤ joint u v
  reflected : ∀ i z, (P.block keys i z).branchMass (P.phase i z) false = ∑ v, joint (i,z) v
  forced : ∀ v, (∑ u, joint u v) ≤ (C : ℝ) * E.weight v.2 / W
  reads : ∀ i z v, 0 < joint (i,z) v → ∃ a x,
    rootTrial v.2 v.1 = some a ∧ M.wire a = List.ofFn x ∧
    hash z.2.1 x = (P.row i z.1 z.2.1 z.2.2).digest
  list : ∀ i z v, 0 < joint (i,z) v → ∀ j < v.1, ∀ a, rootTrial v.2 j = some a →
    ∃ l x, P.list i z.1 l = some x ∧ M.wire a = List.ofFn x

variable {keys : PMF Key} (D : TrialCoupling P keys E)
omit [NeZero W] in
theorem TrialCoupling.fresh {i : Fin C} {z : P.Path} {v : Window M W}
    (pos : 0 < D.joint (i,z) v) : Fresh (rootTrial v.2) v.1 := by
  have mass := (D.reflected i z).symm ▸
    (Finset.single_le_sum (s := Finset.univ) (fun v _ => D.positive (i,z) v) (Finset.mem_univ v))
  have hm : 0 < (P.block keys i z).branchMass (P.phase i z) false := pos.trans_le mass
  have hit : P.hit i z ∧ P.phase i z = false := by
    by_contra bad
    simp [P.block_mass,transitionOn,bad] at hm
  have absent : ¬ P.matched i z.1 z.2.1 z.2.2 := by
    intro h
    have first := hit.1.mpr h
    simp [phase] at hit
    simp [hit.2] at first
  obtain ⟨a,x,read,word,digest⟩ := D.reads i z v pos
  refine ⟨by simp [read], ?_⟩
  intro j hj eq
  obtain ⟨l,y,entry,hy⟩ := D.list i z v pos j hj a (eq.trans read)
  have e : y = x := List.ofFn_inj.mp (hy.symm.trans word)
  exact absent ⟨l,x,e ▸ entry,digest⟩

private theorem uniform_scale {Z : Type} [Fintype Z] {w : ℕ} (p : Z → ℝ)
    (f : Z → Fin w → Prop) (a : ℝ) :
    (∑ v : Fin w × Z, if f v.2 v.1 then a * p v.2 / w else 0) = a * uniformStopMass p f := by
  rw [Fintype.sum_prod_type]
  unfold uniformStopMass
  simp only [mul_div_assoc,Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : f z j <;> simp [h]

include D in
theorem TrialCoupling.bound :
    (∑ i, ∑ j, (P.block keys i (P.index j)).branchMass (P.phase i (P.index j)) false) ≤
      (C : ℝ) * E.missing W := by
  have col (v : Window M W) : (∑ u, D.joint u v) ≤
      if Fresh (rootTrial v.2) v.1 then (C : ℝ) * E.weight v.2 / W else 0 := by
    split
    · exact D.forced v
    · rename_i no
      apply Finset.sum_nonpos
      intro u _
      exact le_of_not_gt (fun h => no (D.fresh (i := u.1) (z := u.2) h))
  calc
    _ = ∑ u : Fin C × P.Path, ∑ v, D.joint u v := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      rw [P.index.sum_comp (fun z => (P.block keys i z).branchMass (P.phase i z) false)]
      simp only [D.reflected]
    _ = ∑ v, ∑ u, D.joint u v := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum (fun v _ => col v)
    _ = _ := by
      rw [Execution.missing,RecorderFirstOccurrence.missingMass_eq_decorated E.Q E.plan W E.fine M.forget]
      exact uniform_scale (E.weight (W := W)) (fun z => Fresh (rootTrial z)) (C : ℝ)

end Program
end
end OwfCommit.CompilerTarget
