import OwfCommit.Circuits.AdaptiveControl.AdaptiveMatchedWidth

/-! Write the fine outcome of each visited node using its own arity.
Pad the completed record once to the known layout width. -/
namespace OwfCommit.AdaptiveStreamAddress

open ClassicalInteraction AdaptivePath

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

def segment {m : ℕ} (outcome : Fin m) : Message :=
  List.ofFn ((FiniteGateSet.basis (Nat.clog 2 m)).symm
    (Fin.castLE (Nat.le_pow_clog Nat.one_lt_two m) outcome))

@[simp] theorem segment_length {m : ℕ} (outcome : Fin m) :
    (segment outcome).length = Nat.clog 2 m := List.length_ofFn

private theorem segment_injective (m : ℕ) : Function.Injective (@segment m) := by
  intro i j eq
  have same := (FiniteGateSet.basis (Nat.clog 2 m)).symm.injective (List.ofFn_injective eq)
  exact Fin.ext (congrArg (fun x : Fin (2^Nat.clog 2 m) => x.val) same)

variable {Ω : Type} {d : ℕ}

def raw : (T : Tree Ω d) → T.Path → Message
  | .leaf _, _ => []
  | .step _ next, ⟨i,path⟩ => segment i ++ raw (next i) path

theorem raw_length_le (T : Tree Ω d) (p : T.Path) : (raw T p).length ≤ T.bits := by
  induction T with
  | leaf o => simp [raw]
  | @step m K next ih =>
    obtain ⟨i,p⟩ := p
    rw [raw,List.length_append,segment_length,Tree.bits]
    exact Nat.add_le_add_left ((ih i p).trans
      (Finset.le_sup (f := fun j => (next j).bits) (Finset.mem_univ i))) _

private theorem take_segment {m : ℕ} (outcome : Fin m) (suffix : Message) :
    (segment outcome ++ suffix).take (Nat.clog 2 m) = segment outcome := by
  rw [← segment_length outcome,List.take_left]

/-- Complete records are prefix-free. Even a zero-width singleton step
has a unique outcome, so both records descend to the same child. -/
theorem raw_prefix (T : Tree Ω d) {p q : T.Path}
    (subword : List.IsPrefix (raw T p) (raw T q)) : p = q := by
  induction T with
  | leaf o => exact Subsingleton.elim (α := Unit) p q
  | @step m K next ih =>
    obtain ⟨i,p⟩ := p
    obtain ⟨j,q⟩ := q
    obtain ⟨suffix,eq⟩ := subword
    change (segment i ++ raw (next i) p) ++ suffix = segment j ++ raw (next j) q at eq
    rw [List.append_assoc] at eq
    have same := congrArg (List.take (Nat.clog 2 m)) eq
    rw [take_segment,take_segment] at same
    have index := segment_injective m same
    subst j
    have tail : raw (next i) p ++ suffix = raw (next i) q := List.append_cancel_left eq
    have path := ih i ⟨suffix,tail⟩
    cases path
    rfl

def padded (T : Tree Ω d) (B : ℕ) (p : T.Path) : Message :=
  raw T p ++ List.replicate (B-(raw T p).length) false

theorem padded_length (T : Tree Ω d) (B : ℕ) (fit : T.bits ≤ B) (p : T.Path) :
    (padded T B p).length = B := by
  simp only [padded,List.length_append,List.length_replicate]
  exact Nat.add_sub_of_le ((raw_length_le T p).trans fit)

private theorem prefix_of_padded (T : Tree Ω d) (B : ℕ) {p q : T.Path}
    (same : padded T B p = padded T B q)
    (short : (raw T p).length ≤ (raw T q).length) :
    List.IsPrefix (raw T p) (raw T q) := by
  have cut := congrArg (List.take (raw T p).length) same
  simp only [padded,List.take_left,List.take_append_of_le_length short] at cut
  let suffix := (raw T q).drop (raw T p).length
  exact ⟨suffix,(congrArg (· ++ suffix) cut).trans (List.take_append_drop (raw T p).length (raw T q))⟩

theorem padded_injective (T : Tree Ω d) (B : ℕ) : Function.Injective (padded T B) := by
  intro p q same
  rcases le_total (raw T p).length (raw T q).length with short | short
  · exact raw_prefix T (prefix_of_padded T B same short)
  · exact (raw_prefix T (prefix_of_padded T B same.symm short)).symm

def bits (T : Tree Ω d) (B : ℕ) (fit : T.bits ≤ B) (p : T.Path) : Bits B :=
  fun i => (padded T B p).get (Fin.cast (padded_length T B fit p).symm i)

@[simp] theorem ofFn_bits (T : Tree Ω d) (B : ℕ) (fit : T.bits ≤ B) (p : T.Path) :
    List.ofFn (bits T B fit p) = padded T B p := by
  let word := padded T B p
  have length : word.length = B := padded_length T B fit p
  change List.ofFn (fun j => word.get (Fin.cast length.symm j)) = word
  exact (List.ofFn_congr length word.get).symm.trans (List.ofFn_get word)

/-- The result uses the known allocation B. No subtree maximum is
evaluated by the encoder. -/
def address (T : Tree Ω d) (B : ℕ) (fit : T.bits ≤ B) : T.Path ↪ Fin (2^B) :=
  (⟨bits T B fit,fun _ _ eq =>
    padded_injective T B (by simpa only [ofFn_bits] using congrArg List.ofFn eq)⟩ :
    T.Path ↪ Bits B).trans (FiniteGateSet.basis B).toEmbedding

open GuessCircuitCost AdaptiveVerifierProgram AdaptiveVerifierTree AdaptiveMatchedWidth

noncomputable def matchedAddress (A : Program) (P : BitProtocol) (J : Round) :
    (matchedTree A P J).Path ↪ Fin (2^budget A P J.n J.h J.d) :=
  address (matchedTree A P J) (budget A P J.n J.h J.d) (matchedTree_bits A P J)

end OwfCommit.AdaptiveStreamAddress
