import V19EarlyDisclosure

/-! Separate the measured weight of a first opening from the wire mass
of the actual second-phase execution. -/
namespace OwfCommit.V19MeasuredSuffix
open NativeHonestTree V19Parameters ClassicalInteraction SharedHiding TwoPhaseCommitment TwoPhaseReplay
open NativePhaseHiding V19EarlyDisclosure V19FallbackCheckpoint
open scoped Classical BigOperators
noncomputable section
variable {D : ℕ → ℕ} {F : NativeTargetHash.Family} (K : V19Grid.KeyWire F) (f : FunctionFamily D)
  {n : ℕ} (h : output n 0 < n) (A : TreeThresholds (f n) (depth n))
  {messages : Finset Message} (Q : ReplyPolicy messages)
private abbrev k := (V19Grid.schedule K f).secondRounds n
private abbrev H := NativeTreeProtocol.primitives (image (f n)) (K.target n) V19Mask.bitHash
private abbrev Late := ReplyPath (↥messages) (k K f (n := n))

def staged (p : Transcript × ℝ) (t : TwoPhaseTape) (q : Late K f (n := n) (messages := messages)) : Observation ((V19Grid.schedule K f).inputPred n) :=
  let recd := (S K f).recordedFirst (T K f h A) p.1
  let sent := fun v => recd.elim [] (fun (_,o) => (t.secondChecked (H K f (n := n)) ((T K f h A).firstProof o) v).message)
  let wp := weightedPrefix (shiftPolicy Q p.1) sent (k K f (n := n)) [] q
  ⟨p.1,p.1++wp.1,p.2*wp.2,recd.map (fun (_,o) => completedIndex (H K f (n := n)) t ((T K f h A).firstProof o) wp.1)⟩

private theorem weight {c : Prop} [Decidable c] (x y z a b : ℝ) :
    (if c then x*(y*(z*(a*b))) else 0) = (if c then x*(y*(z*a)) else 0)*b := by
  by_cases hc : c <;> simp [hc,mul_assoc]

theorem observe_staged (a : Early K f (n := n) (messages := messages)) (q : Late K f (n := n) (messages := messages))
    (z : V19FallbackLaw.Other K f (n := n)) :
    observe K f h A Q (a.1,a.2,q) z = staged K f h A Q
      (offeredOnTree K f Q (z.2.2.1.firstTree (image (f n))) z.1 z.2.2.2 a) z.2.2.1 q := by
  unfold observe staged offeredOnTree
  simp only [V19SelectedFallback.firstValue, V19NativeDisclosures.firstOpening_eq_firstTree]
  congr 1
  exact weight (c := choice (S K f (n := n)) a.2.1.val a.2.2.1.val = some true) _ _ _ _ _

def readAt (prior w : Transcript) (t : TwoPhaseTape) : Option (Bits (N K f (n := n))) :=
  ((S K f).recordedFirst (T K f h A) prior).bind (fun (_,o) => completedIndex (H K f (n := n)) t ((T K f h A).firstProof o) w)

theorem staged_sum (p : Transcript × ℝ) (t : TwoPhaseTape) (w : Transcript) (i : Bits (N K f (n := n))) :
    (∑ q : Late K f (n := n) (messages := messages),
      let o := staged K f h A Q p t q
      if o.transcript = p.1 ++ w ∧ o.completed = some (some i) then o.weight else 0) =
      (if ((S K f).recordedFirst (T K f h A) p.1).isSome then p.2 else 0) *
        (if w.length = k K f (n := n) ∧ readAt K f h A p.1 w t = some i then wireMass Q p.1 w else 0) := by
  unfold staged readAt
  cases eq : (S K f).recordedFirst (T K f h A) p.1 with
  | none => simp
  | some pair =>
    rcases pair with ⟨σ,r⟩
    simp only [Option.elim_some,Option.map_some,Option.some.injEq,Option.bind_some,Option.isSome_some,
      ite_true,List.append_cancel_left_eq]
    rw [← V19SecondWireRows.suffix_mass Q p.1 w (k K f (n := n)) _ i (H K f (n := n)) t ((T K f h A).firstProof r), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    split <;> simp_all

/-- A group is indexed by its public transcript alone. -/
abbrev publicTag : V19CompletedRows.Tag K f (n := n) (messages := messages) Unit := fun _ _ => ()

private abbrev state := V19FallbackLaw.Other K f (n := n)

theorem atoms (ctx w : Transcript) (i : Bits (N K f (n := n))) (a : Early K f (n := n) (messages := messages))
    (z : state K f (n := n)) :
    (∑ q : Late K f (n := n) (messages := messages),
       V19CompletedRows.atom K f h A Q (publicTag K f) (ctx,()) (ctx ++ w) (some i) a q z) =
      if (early K f h A Q a z).1 = ctx then
        (early K f h A Q a z).2 *
          (if w.length = k K f (n := n) ∧ readAt K f h A ctx w z.2.2.1 = some i then wireMass Q ctx w else 0)
      else 0 := by
  let p := offeredOnTree K f Q (z.2.2.1.firstTree (image (f n))) z.1 z.2.2.2 a
  change _ = if p.1 = ctx then _ else _
  by_cases eq : p.1 = ctx
  · subst ctx
    rw [ite_eq_left rfl]
    refine Eq.trans (Finset.sum_congr rfl (fun q _ => ?_)) (staged_sum K f h A Q p z.2.2.1 w i)
    unfold V19CompletedRows.atom V19CompletedRows.path
    rw [show observe K f h A Q _ z = staged K f h A Q p z.2.2.1 q from observe_staged K f h A Q a q z]
    dsimp only
    have pre : (staged K f h A Q p z.2.2.1 q).openingPrefix = p.1 := rfl
    simp [pre,publicTag]
  · rw [ite_eq_right eq]
    apply Finset.sum_eq_zero
    intro q _
    unfold V19CompletedRows.atom V19CompletedRows.path
    rw [show observe K f h A Q _ z = staged K f h A Q p z.2.2.1 q from observe_staged K f h A Q a q z]
    apply ite_eq_right
    intro hit
    exact eq (congrArg Prod.fst hit.1)

theorem mass_eq (ctx w : Transcript) (i : Bits (N K f (n := n))) :
    V19CompletedRows.mass K f h A Q (publicTag K f) (ctx,()) (ctx++w) (some i) =
    mean (fun s => ∑ a : Early K f (n := n) (messages := messages),
      let z := (V19FallbackLaw.split K f h A true s).1
      if (early K f h A Q a z).1 = ctx then (early K f h A Q a z).2 *
        (if w.length = k K f (n := n) ∧ readAt K f h A ctx w z.2.2.1 = some i then wireMass Q ctx w else 0) else 0) := by
  unfold V19CompletedRows.mass
  simp_rw [← mean_sum]
  apply mean_congr
  intro s
  exact Finset.sum_congr rfl (fun a _ => atoms K f h A Q ctx w i a _)

end
end OwfCommit.V19MeasuredSuffix
