import OwfCommit.Binding.ResponseReflection

/-!
# Finite response sectors from the prover's instruments

The selected prefix is a classical mixture. The two challenge responses use
the same prechallenge state, with separate initialized workspace inside each
history sector. A block diagonal change of basis undoes the first response
and runs the second. The public graph, transcript and edge schedule are
constant throughout that sector.
-/

namespace OwfCommit.NativeResponseSectors

open Matrix ProverResponseLaw ProverInstruments ResponseMeasurement
open ArgumentReduction HamiltonianProtocol
open scoped Classical ComplexOrder ENNReal InnerProductSpace

noncomputable section

local notation "embed" => ProverResponseLaw.insert

private theorem insert_gram {d e : ℕ} (coord : Fin d ↪ Fin e) :
    (embed coord)ᴴ * embed coord = 1 := by
  ext i j : 1
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (coord i) (Finset.mem_univ _)]
  · simp [ProverResponseLaw.insert, Matrix.conjTranspose_apply, Matrix.one_apply,
      coord.injective.eq_iff]
  · intro y _ hy
    simp [ProverResponseLaw.insert, Matrix.conjTranspose_apply, hy]

private theorem multiply_insert {d e : ℕ} (G : Operator e) (f : Fin d ↪ Fin e)
    (i : Fin e) (j : Fin d) : (G * embed f) i j = G i (f j) := by
  simp [Matrix.mul_apply, ProverResponseLaw.insert, mul_ite]

private theorem insert_mul_entry {s d e : ℕ} (B : Matrix (Fin d) (Fin s) ℂ)
    (f : Fin d ↪ Fin e) (i : Fin d) (j : Fin s) :
    (embed f * B) (f i) j = B i j := by
  simp [Matrix.mul_apply, ProverResponseLaw.insert, ite_mul, f.injective.eq_iff]

private theorem insert_mul_outside {s d e : ℕ} (B : Matrix (Fin d) (Fin s) ℂ)
    (f : Fin d ↪ Fin e) (i : Fin e) (j : Fin s) (h : i ∉ Set.range f) :
    (embed f * B) i j = 0 := by
  have hn (a : Fin d) : i ≠ f a := fun eq => h ⟨a, eq.symm⟩
  simp [Matrix.mul_apply, ProverResponseLaw.insert, hn]

variable {K R : _} {U : Family R} {D : WitnessPreservingReduction K R}
    {A : U.Program} {P : BitProtocol} {n m size : ℕ}
    (index : Fin size ≃ (before U D A P n).support)

private abbrev PreparedAt (i : Fin size) := (index i).val

private abbrev responseAt (b : Bool) (i : Fin size) := response U A P n b (PreparedAt index i)
private abbrev inDim (i : Fin size) := (PreparedAt index i).quantum.1
private abbrev outDim (b : Bool) (i : Fin size) := (responseAt index b i).outDim
private abbrev workDim (i : Fin size) := inDim index i + (outDim index false i + outDim index true i)

private def initLocal (i : Fin size) : Fin (inDim index i) ↪ Fin (workDim index i) :=
  ⟨fun a => finSumFinEquiv (.inl a), fun _ _ h => Sum.inl.inj (finSumFinEquiv.injective h)⟩

private def outLocal (b : Bool) (i : Fin size) : Fin (outDim index b i) ↪ Fin (workDim index i) := by
  cases b
  · exact ⟨fun a => finSumFinEquiv (.inr (finSumFinEquiv (.inl a))), fun _ _ h =>
      Sum.inl.inj (finSumFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective h)))⟩
  · exact ⟨fun a => finSumFinEquiv (.inr (finSumFinEquiv (.inr a))), fun _ _ h =>
      Sum.inr.inj (finSumFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective h)))⟩

private def localDilation (b : Bool) (i : Fin size) :
    Matrix (Fin (workDim index i)) (Fin (inDim index i)) ℂ :=
  embed (outLocal index b i) * (responseAt index b i).dilation

private theorem localDilation_gram (b : Bool) (i : Fin size) :
    (localDilation index b i)ᴴ * localDilation index b i = 1 := by
  let J := (responseAt index b i).dilation
  let E := embed (outLocal index b i)
  change (E * J)ᴴ * (E * J) = 1
  rw [Matrix.conjTranspose_mul]
  calc
    _ = Jᴴ * (Eᴴ * E) * J := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [insert_gram, Matrix.mul_one]; exact InstrumentDilation.embed_isometry _

set_option backward.isDefEq.respectTransparency false in
private theorem disjoint_response (b : Bool) (i : Fin size) :
    (embed (initLocal index i))ᴴ * localDilation index b i = 0 := by
  unfold localDilation
  rw [← Matrix.mul_assoc,ResponseReflection.disjoint,Matrix.zero_mul]
  cases b <;> intro a y same <;> cases finSumFinEquiv.injective same

private def localGate (b : Bool) (i : Fin size) : Matrix.unitaryGroup (Fin (workDim index i)) ℂ :=
  ResponseReflection.gate (embed (initLocal index i)) (localDilation index b i)
    (insert_gram _) (localDilation_gram index b i) (disjoint_response index b i)

set_option backward.isDefEq.respectTransparency false in
private theorem localGate_column (b : Bool) (i : Fin size) (x : Fin (workDim index i))
    (j : Fin (inDim index i)) :
    (localGate index b i : Operator _) x (initLocal index i j) = localDilation index b i x j := by
  rw [← multiply_insert (localGate index b i : Operator _) (initLocal index i) x j]
  exact congrFun (congrFun (ResponseReflection.initialized _ _ (insert_gram _) (disjoint_response index b i)) x) j

private abbrev Space := Σ i : Fin size, Fin (workDim index i)

def dimension : ℕ := Fintype.card (Space index)

private def coordinate : Space index ≃ Fin (dimension index) := Fintype.equivFin _
private def tag (j : Fin (dimension index)) : Fin size := ((coordinate index).symm j).1

private def input : (Σ i : Fin size, Fin (inDim index i)) ↪ Fin (dimension index) :=
  ⟨fun p => coordinate index ⟨p.1, initLocal index p.1 p.2⟩, fun a b h => by
    obtain ⟨i,u⟩ := a
    obtain ⟨j,v⟩ := b
    have he := (coordinate index).injective h
    have ht := congrArg Sigma.fst he
    cases ht
    cases (initLocal index i).injective (Sigma.mk.inj_iff.mp he).2.eq
    rfl⟩

private def output (b : Bool) :
    (Σ i : Fin size, Fin (outDim index b i)) ↪ Fin (dimension index) :=
  ⟨fun p => coordinate index ⟨p.1, outLocal index b p.1 p.2⟩, fun a b' h => by
    obtain ⟨i,u⟩ := a
    obtain ⟨j,v⟩ := b'
    have he := (coordinate index).injective h
    have ht := congrArg Sigma.fst he
    cases ht
    cases (outLocal index b i).injective (Sigma.mk.inj_iff.mp he).2.eq
    rfl⟩

@[simp] private theorem tag_input (i : Fin size) (j : Fin (inDim index i)) :
    tag index (input index ⟨i,j⟩) = i := by
  exact congrArg Sigma.fst ((coordinate index).symm_apply_apply ⟨i,initLocal index i j⟩)

@[simp] private theorem tag_output (b : Bool) (i : Fin size) (j : Fin (outDim index b i)) :
    tag index (output index b ⟨i,j⟩) = i := by
  exact congrArg Sigma.fst ((coordinate index).symm_apply_apply ⟨i,outLocal index b i j⟩)

private def gate (b : Bool) : Matrix.unitaryGroup (Fin (dimension index)) ℂ := by
  let Q (i : Fin size) := (localGate index b i : Operator (workDim index i))
  let e := (coordinate index).symm
  refine ⟨(blockDiagonal' Q).submatrix e e, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul]
  have hl : (fun i => (Q i)ᴴ * Q i) = 1 := by
    funext i
    exact Unitary.coe_star_mul_self (localGate index b i)
  rw [hl, Matrix.blockDiagonal'_one, Matrix.submatrix_one_equiv]

private theorem gate_local (b : Bool) (i j : Fin (dimension index)) (h : tag index i ≠ tag index j) :
    (gate index b : Operator _) i j = 0 := by
  change Matrix.blockDiagonal' (fun k => (localGate index b k : Operator (workDim index k)))
    ((coordinate index).symm i) ((coordinate index).symm j) = 0
  exact Matrix.blockDiagonal'_apply_ne _ _ _ h

set_option backward.isDefEq.respectTransparency false in
private theorem gate_initialized (b : Bool) (i : Fin size) :
    (gate index b : Operator _) * embed (component (input index) i) =
      embed (component (output index b) i) * (responseAt index b i).dilation := by
  ext a j : 1
  rw [multiply_insert]
  obtain ⟨⟨k,l⟩, rfl⟩ := (coordinate index).surjective a
  by_cases hk : k = i
  · subst k
    have lhs : (gate index b : Operator _) (coordinate index ⟨i,l⟩) (input index ⟨i,j⟩) =
        localDilation index b i l j := by
      change blockDiagonal' (fun k => (localGate index b k : Operator (workDim index k)))
        ((coordinate index).symm (coordinate index ⟨i,l⟩))
        ((coordinate index).symm (coordinate index ⟨i,initLocal index i j⟩)) = _
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply_eq]
      exact localGate_column index b i l j
    change (gate index b : Operator _) _ (input index ⟨i,j⟩) = _
    rw [lhs]
    by_cases hl : l ∈ Set.range (outLocal index b i)
    · obtain ⟨r, rfl⟩ := hl
      unfold localDilation
      rw [insert_mul_entry]
      exact (insert_mul_entry _ (component (output index b) i) r j).symm
    · rw [localDilation, insert_mul_outside _ _ _ _ hl]
      symm
      apply insert_mul_outside
      rintro ⟨r, hr⟩
      exact hl ⟨r, (Sigma.mk.inj_iff.mp ((coordinate index).injective hr)).2.eq⟩
  · have hf : tag index (coordinate index ⟨k,l⟩) ≠
        tag index (component (input index) i j) := by
      change tag index (coordinate index ⟨k,l⟩) ≠ tag index (input index ⟨i,j⟩)
      have ht : tag index (coordinate index ⟨k,l⟩) = k :=
        congrArg Sigma.fst ((coordinate index).symm_apply_apply ⟨k,l⟩)
      rw [tag_input, ht]
      exact hk
    rw [gate_local index b _ _ hf]
    symm
    apply insert_mul_outside
    rintro ⟨r, hr⟩
    exact hk (congrArg Sigma.fst ((coordinate index).injective hr)).symm

private def Local (G : Operator (dimension index)) : Prop :=
  ∀ i j, tag index i ≠ tag index j → G i j = 0

private theorem local_mul {C E : Operator (dimension index)} (hc : Local index C)
    (he : Local index E) : Local index (C * E) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro a _
  by_cases hi : tag index i = tag index a
  · simp [he a j (fun hj => h (hi.trans hj))]
  · simp [hc i a hi]

private theorem local_adjoint {E : Operator (dimension index)} (he : Local index E) :
    Local index Eᴴ := by
  intro i j h
  simp [Matrix.conjTranspose_apply, he j i h.symm]

private def rotation : Matrix.unitaryGroup (Fin (dimension index)) ℂ :=
  gate index true * (gate index false)⁻¹

private theorem rotation_local : Local index (rotation index : Operator _) := by
  change Local index ((gate index true : Operator _) * star (gate index false : Operator _))
  rw [Matrix.star_eq_conjTranspose]
  exact local_mul index (gate_local index true) (local_adjoint index (gate_local index false))

private def checkpoint : Operator (dimension index) :=
  preparedDensity (before U D A P n) index (input index)

private theorem checkpoint_local : Local index (checkpoint index) := by
  intro i j h
  unfold checkpoint preparedDensity
  rw [Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro k _
  let c := component (input index) k
  let ρ := (PreparedAt index k).quantum.2.density
  have hp (i : Fin (dimension index)) (hi : tag index i ≠ k) (a : Fin (inDim index k)) :
      embed c i a = 0 := by
    change (if i = c a then 1 else 0) = _
    split
    · rename_i eq
      subst i
      exact (hi (tag_input index k a)).elim
    · rfl
  change ((prefixWeight (before U D A P n) index k : ℂ) •
    (embed c * ρ * (embed c)ᴴ)) i j = 0
  by_cases hi : tag index i = k
  · have hj : tag index j ≠ k := fun hj => h (hi.trans hj.symm)
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hp j hj,
      star_zero, mul_zero, Finset.sum_const_zero, smul_zero]
  · simp only [Matrix.smul_apply, Matrix.mul_apply, hp i hi, zero_mul,
      Finset.sum_const_zero, smul_zero]

private def density : Operator (dimension index) :=
  let G : Operator (dimension index) := gate index false
  G * checkpoint index * Gᴴ

private theorem density_local : Local index (density index) :=
  local_mul index (local_mul index (gate_local index false) (checkpoint_local index))
    (local_adjoint index (gate_local index false))

private def word (b : Bool) (j : Fin (dimension index)) : Message :=
  if h : j ∈ Set.range (output index b) then
    let p := Classical.choose h
    ((responseAt index b p.1).read p.2).word
  else []

private theorem word_output (b : Bool) (i : Fin size) (j : Fin (outDim index b i)) :
    word index b (output index b ⟨i,j⟩) = ((responseAt index b i).read j).word := by
  have hm : output index b ⟨i,j⟩ ∈ Set.range (output index b) := ⟨⟨i,j⟩, rfl⟩
  have h := (output index b).injective (Classical.choose_spec hm)
  unfold word
  rw [dite_eq_left hm]
  exact congrArg (fun p : Σ i : Fin size, Fin (outDim index b i) =>
    ((responseAt index b p.1).read p.2).word) h

private def layout (b : Bool) : Layout (dimension index) m where
  vertices j := (PreparedAt index (tag index j)).graph.vertices
  graph j := (PreparedAt index (tag index j)).graph.graph
  transcript j := (PreparedAt index (tag index j)).transcripts
  slot j e := (edgeOrder (PreparedAt index (tag index j)).graph.vertices)[e.val]?
  word := word index b

private theorem layout_read (b : Bool) (i : Fin size) (j : Fin (outDim index b i)) :
    SelectedWire.packet (layout (m := m) index b) (output index b ⟨i,j⟩) =
      (responseAt index b i).read j := by
  let packetAt (i : Fin size) (w : Message) : SelectedWire.Packet :=
    ⟨(PreparedAt index i).graph, (PreparedAt index i).transcripts, w⟩
  change packetAt (tag index (output index b ⟨i,j⟩))
    (word index b (output index b ⟨i,j⟩)) = _
  refine (congrArg₂ packetAt (tag_output index b i j) (word_output index b i j)).trans ?_
  unfold Response.read
  split <;> rfl

private theorem transcript_eq {b b' : Bool} (e : Fin m) {i j : Fin (dimension index)}
    (h : tag index i = tag index j) :
    (layout index b').full.labels.transcript e i = (layout index b).full.labels.transcript e j := by
  exact congrArg (fun i => ((edgeOrder (PreparedAt index i).graph.vertices)[e.val]?.map
    (PreparedAt index i).transcripts).getD []) h

private theorem presence_eq {b b' : Bool} (e : Fin m) {i j : Fin (dimension index)}
    (h : tag index i = tag index j) :
    (layout index b').full.labels.present e i = (layout index b).full.labels.present e j := by
  exact congrArg (fun i => (edgeOrder (PreparedAt index i).graph.vertices)[e.val]?.isSome) h

/-- Realize the two challenge responses in a common finite workspace. The
index enumerates the support of the actual selected-prefix distribution. -/
def round (m : ℕ) : Round P n (dimension index) m where
  layout := layout index
  density := density index
  positive := (preparedDensity_positive _ _ _).mul_mul_conjTranspose_same _
  normalized := by
    unfold density
    rw [Matrix.trace_mul_cycle, ← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self,
      Matrix.one_mul]
    exact preparedDensity_normalized _ _ _
  rotation := rotation index
  classicalTranscript e i j hn :=
    density_local index i j fun ht => hn (transcript_eq index e ht)
  classicalPresence e i j hn :=
    density_local index i j fun ht => hn (presence_eq index e ht)
  preservesTranscript e i j hn :=
    transcript_eq index e (by by_contra h; exact hn (rotation_local index i j h))

private theorem response_gate (b : Bool) :
    responseGate (round index m) (gate index false : Operator (dimension index)) b =
      (gate index b : Operator (dimension index)) := by
  cases b
  · rfl
  · change (rotation index : Operator (dimension index)) *
      (gate index false : Operator (dimension index)) = (gate index true : Operator (dimension index))
    have h : (rotation index * gate index false) = gate index true := by
      simp [rotation, mul_assoc]
    exact congrArg Subtype.val h

/-- The same initialized mixture and packet law give the sector certificate
required by the wire soundness theorem. -/
def sectors (m : ℕ) : Sectors U D A P n (round index m) where
  size := size
  index := index
  input := input index
  output := output index
  checkpoint := checkpoint index
  prepared := rfl
  full := gate index false
  fullState := rfl
  operation b i := by rw [response_gate]; exact gate_initialized index b i
  wire := layout_read index

/-- Derive the acceptance probabilities directly from the prover's prefix and
the actual graph wire verifier. -/
theorem accepts (m : ℕ) (hc : PerfectlyCorrect P) (b : Bool) :
    (round index m).tests.accept b =
      ((U.machines.selectedAgainst D WireSoundness.verifier A P n b) true).toReal :=
  SelectedWire.round_accept _ U.machines D A hc b ((sectors index m).packets b)

private theorem graph_of_select {σ α : Type} (F : PrefixExecution.Process σ)
    (fallback : PMF α) (live : ℕ → σ → PMF α) (ok : α → Prop)
    (hf : ∀ p ∈ fallback.support, ok p)
    (hl : ∀ j s p, p ∈ (live j s).support → ok p) (j : ℕ) {p : α}
    (hp : p ∈ (SelectedWire.select F fallback live j).support) : ok p := by
  induction j with
  | zero => exact hf p hp
  | succ j ih =>
    rw [SelectedWire.select, PMF.mem_support_bind_iff] at hp
    obtain ⟨b, _, hp⟩ := hp
    cases b
    · exact ih hp
    · simp only [ite_true, PMF.mem_support_bind_iff] at hp
      obtain ⟨state, _, hp⟩ := hp
      cases state with
      | none => exact hf p hp
      | some s => exact hl j s p hp

/-- Every actual prechallenge sector has the fixed graph belonging to a
generated false input, including the fallback and abort sectors. -/
theorem selected_graph {p : Prepared (U.machines.Memory A n) P n}
    (hp : p ∈ (before U D A P n).support) :
    ∃ x ∈ (U.generate A n).support, p.graph = D.target n x.statement := by
  rw [before, PMF.mem_support_bind_iff] at hp
  obtain ⟨x, hx, hp⟩ := hp
  refine ⟨x, hx, graph_of_select _ _ _ (fun q => q.graph = D.target n x.statement) ?_ ?_ _ hp⟩
  · intro q hq
    rw [fallbackBefore, PMF.mem_support_bind_iff] at hq
    obtain ⟨s, _, hq⟩ := hq
    rw [PMF.mem_support_map_iff] at hq
    obtain ⟨r, _, rfl⟩ := hq
    rfl
  · intro j s q hq
    rw [liveBefore, PMF.mem_support_map_iff] at hq
    obtain ⟨c, _, rfl⟩ := hq
    cases c <;> rfl

theorem sector_nonHamiltonian (i : Fin size) :
    ¬ Hamiltonian (PreparedAt index i).graph.graph := by
  obtain ⟨x, _, hg⟩ := selected_graph (D := D) (index i).property
  rw [hg]
  exact D.false_target n x.falseInstance

/-- Supply the remaining opening bookkeeping and attack gates on the
concrete response workspace. The dependent equation fixes both its size
and its actual response round. -/
abbrev OpeningCircuit {P : BitProtocol} {n d m : ℕ} (Q : Round P n d m) :=
  { L : CircuitSoundness.Length P n m //
    (⟨L.dim, L.round⟩ : (d : ℕ) × Round P n d m) = ⟨d,Q⟩ }

private theorem assembled_sectors (L : OpeningCircuit (round index m)) :
    Nonempty (Sectors U D A P n L.val.round) := by
  let Legal (Q : (d : ℕ) × Round P n d m) : Prop := Nonempty (Sectors U D A P n Q.2)
  have h : Legal ⟨dimension index, round index m⟩ := ⟨sectors index m⟩
  exact Eq.mpr (congrArg Legal L.property) h

/-- The compilation consumes finite generator support and the physical
opening attack. Its response sectors and their Born law come from the
prover instruments and are not certificate inputs. -/
def compilation {K R} (D : WitnessPreservingReduction K R) (U : Family R)
    (E : ExecutionModel) (P : BitProtocol) (slots : U.Program → ℕ → ℕ)
    (poly : ∀ A, ∃ k, ∀ᶠ n in Filter.atTop, slots A n ≤ (n+1)^k)
    (finite : ∀ A n, (U.generate A n).support.Finite)
    (length : ∀ A n, OpeningCircuit (round (beforeIndex U D A P n (finite A n)) (slots A n)))
    (attacker : U.Program → E.Attack)
    (attackLaw : ∀ A, ∀ᶠ n in Filter.atTop, Nonempty
      (OpeningRepresentation.Map (length A n).val.test (E.openingTest P (attacker A) n))) :
    CircuitSoundness.Compilation D U E P where
  slots := slots
  polynomial := poly
  run := fun A n => (length A n).val
  sectors := fun A => Filter.Eventually.of_forall fun n => assembled_sectors _ (length A n)
  attacker := attacker
  implements := attackLaw

/-- Native data remaining after deriving the response workspace and its
Born probabilities from the prover's instruments. -/
structure AttackImplementation {K R} (D : WitnessPreservingReduction K R)
    (U : Family R) (E : ExecutionModel) (P : BitProtocol) where
  slots : U.Program → ℕ → ℕ
  polynomial : ∀ A, ∃ k, ∀ᶠ n in Filter.atTop, slots A n ≤ (n+1)^k
  finite : ∀ A n, (U.generate A n).support.Finite
  length : ∀ A n, OpeningCircuit (round (beforeIndex U D A P n (finite A n)) (slots A n))
  attacker : U.Program → E.Attack
  attackLaw : ∀ A, ∀ᶠ n in Filter.atTop, Nonempty
    (OpeningRepresentation.Map (length A n).val.test (E.openingTest P (attacker A) n))

def AttackImplementation.compile {K R D U E P}
    (L : AttackImplementation (K := K) (R := R) D U E P) :
    CircuitSoundness.Compilation D U E P :=
  compilation D U E P L.slots L.polynomial L.finite L.length L.attacker L.attackLaw

end
end OwfCommit.NativeResponseSectors
