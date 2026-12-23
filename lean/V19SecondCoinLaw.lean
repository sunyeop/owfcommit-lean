import V19SecondJobReplies
import V19ResampledTrial

/-! The selected second receiver block has exactly the independent
postorder job law when the key and later-copy tapes are fixed. -/
namespace OwfCommit.V19SecondCoinLaw

open NativeTape.Reader NativeHonestTree NativeTreeProtocol TwoPhaseCommitment
open V19PublicKey V19FutureTape V19ResampledTrial
open scoped Classical
noncomputable section

private def alignWidth {a b : ℕ} (size : a = b) : Bits a ≃ Bits b :=
  Equiv.arrowCongr (finCongr size) (Equiv.refl Bool)

private theorem read_suffix {a b r : ℕ} (fits : a ≤ r) (readerFits : a+b ≤ r)
    (size : r-a = b) (u : Bits r) :
    (splitTape a b (V19Grid.prefixBits readerFits u)).2 = alignWidth size ((splitTree fits u).2) := by
  funext j
  change u (Fin.castLE readerFits (Fin.natAdd a j)) =
    u (Fin.cast (Nat.add_sub_of_le fits) (Fin.natAdd a (Fin.cast size.symm j)))
  exact congrArg u (Fin.ext rfl)

private theorem shape_jobs (s : Shape) : publicJobs (shapeTree true 0 s).postorder = secondOrder s := by
  induction s with
  | source => rfl
  | parent id p q arity children ih =>
    simp only [shapeTree,Tree.join,Tree.postorder,secondOrder,publicJobs,List.map_append,List.map_flatten,
      List.map_ofFn,Function.comp_def,List.map_singleton,Job.parent]
    congr 2
    exact congrArg List.ofFn (funext fun j => ih j)

private theorem postorder_nodup (s : Shape) (unique : s.ids.Nodup) :
    ((secondOrder s).map Prod.fst).Nodup := by
  let T := shapeTree true 0 s
  have ids : T.preorderIds.Nodup := (shapeTree_ids true 0 s).symm ▸ unique
  have chronological : (T.postorder.map Job.id).Nodup := T.postorder_perm_ids.symm.nodup ids
  rw [← shape_jobs s]
  simpa only [publicJobs,List.map_map,Function.comp_def,T] using chronological

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (I : Index F) (f : FunctionFamily d)
  (n : ℕ) (normal : (V19Grid.schedule I.wire f).normal n = true)
private abbrev A := V19Grid.schedule I.wire f
variable (i : Fin ((A I f).copies.count n))
private abbrev shape := V19SourceClock.shape I.wire f n normal i
private abbrev jobs := secondOrder (shape I f n normal i)
private abbrev fstWidth := V19FutureTape.firstWidth I.wire f n normal i
private abbrev fit := V19FutureTape.firstWidth_le I.wire f n normal i

private theorem receiver_size : (receiver (shape I f n normal i)).width = (A I f).treeReceiver n := by
  let h := (V19Grid.normal_iff I.wire f n).mp normal
  let θ := V19Grid.thresholdAt I.wire f n h ((A I f).copies.pair n i).1
  have common := (V19Grid.receiverWidth_eq I.wire f n h).symm
  rw [V19Grid.inputPred_eq I.wire f n] at common
  exact ((V19Grid.clock_width_agreement (d := d n) θ (V19Grid.firstVariant h) h (Nat.zero_lt_succ _)).2.2.trans common)

private theorem second_size : (A I f).treeReceiver n - fstWidth I f n normal i =
    (table (jobs I f n normal i)).width := by
  rw [← receiver_size I f n normal i]
  change fstWidth I f n normal i + (table (jobs I f n normal i)).width - fstWidth I f n normal i = _
  omega

/-- The second block in `keyTape` and the second job table have exactly
the same width. -/
def align : SecondTape I f n i normal ≃ Bits (table (jobs I f n normal i)).width :=
  alignWidth (second_size I f n normal i)

private theorem jobs_nodup : ((jobs I f n normal i).map Prod.fst).Nodup := by
  apply postorder_nodup
  exact Shape.v19_ids_nodup _ _ _ _

theorem rowTable_keyTape (key : Index.Keys F n) (second : SecondTape I f n i normal)
    (later : LaterTape I f n i) :
    V19SecondJobReplies.rowTable I.wire f n normal i (keyTape I f n i normal key second later) =
      (table (jobs I f n normal i)).read (align I f n normal i second) := by
  let tape := keyTape I f n i normal key second later
  let u := ((A I f).setup n).receiverTreeTape ((A I f).copies.receiverTape n tape i)
  have phaseTwo : (splitTree (fit I f n normal i) u).2 = second := by
    exact congrArg Prod.snd (join_selected (A I f) n i (fit I f n normal i) true
      (blankPast I f n i normal) ((V19KeyInjection.send I f n key, second),later)).2.2
  have readerFits : fstWidth I f n normal i + (table (jobs I f n normal i)).width ≤
      (A I f).treeReceiver n := (receiver_size I f n normal i).le
  rw [V19SecondJobReplies.rowTable_suffix]
  change (table (jobs I f n normal i)).read
    ((splitTape (fstWidth I f n normal i) (table (jobs I f n normal i)).width
      (V19Grid.prefixBits readerFits u)).2) = _
  exact congrArg (table (jobs I f n normal i)).read
    ((read_suffix (fit I f n normal i) readerFits
      (second_size I f n normal i) u).trans (congrArg (align I f n normal i) phaseTwo))

/-- For any fixed key and later tape, the actual second-phase replies on
uniform selected second bits have precisely the independent job-word law. -/
theorem words_law (key : Index.Keys F n) (later : LaterTape I f n i) :
    (PMF.uniformOfFintype (SecondTape I f n i normal)).map
      (fun second => V19SecondJobReplies.words I.wire f n normal i (keyTape I f n i normal key second later)) =
      V19ParentJobCoins.wordLaw (jobs I f n normal i) := by
  have words : (fun second => V19SecondJobReplies.words I.wire f n normal i
        (keyTape I f n i normal key second later)) =
      (fun bits => repliesTo ((table (jobs I f n normal i)).read bits) (jobs I f n normal i)) ∘
        align I f n normal i := by
    funext second
    simp only [V19SecondJobReplies.words,Function.comp_apply,rowTable_keyTape]
  rw [words,← PMF.map_comp,PermutationDecoder.map_uniform (align I f n normal i)]
  have law := V19ParentJobCoins.table_wordLaw _ (jobs_nodup I f n normal i)
  rwa [NativeTape.Reader.law,PMF.map_comp] at law

end
end OwfCommit.V19SecondCoinLaw
