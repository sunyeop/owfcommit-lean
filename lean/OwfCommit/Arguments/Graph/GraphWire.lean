import OwfCommit.Model.ProtocolCost

/-!
# Binary graph openings

The initial bit selects the response kind. The full response lists the
permutation images in vertex order, then one witness for each public edge in
lexicographic order. A cycle response marks each edge in that same order and
includes a witness precisely for the marked edges.

A vertex index uses a fixed-width unary word with one position per vertex.
An opening has a unary length prefix followed by the exact raw witness bits.
Every numeric parser is bounded by the public graph size or the actual input.
-/

namespace OwfCommit.GraphWire

open HamiltonianProtocol
open scoped BigOperators

/-- Read the first zero-terminated unary number. -/
def readUnary : Message → Option (ℕ × Message)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (readUnary rest).map fun (n, suffix) => (n + 1, suffix)

@[simp] theorem readUnary_prefix (n : ℕ) (suffix : Message) :
    readUnary (List.replicate n true ++ false :: suffix) = some (n, suffix) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, readUnary, ih]

/-- Read exactly the announced width, failing on a short input. -/
def takeExact : ℕ → Message → Option (Message × Message)
  | 0, word => some ([], word)
  | _ + 1, [] => none
  | n + 1, b :: rest => (takeExact n rest).map fun (word, suffix) => (b :: word, suffix)

@[simp] theorem takeExact_append (word suffix : Message) :
    takeExact word.length (word ++ suffix) = some (word, suffix) := by
  induction word with
  | nil => rfl
  | cons b rest ih => simp [takeExact, ih]

def frame (word : Message) : Message :=
  List.replicate word.length true ++ false :: word

@[simp] theorem frame_length (word : Message) : (frame word).length = 2 * word.length + 1 := by
  simp only [frame, List.length_append, List.length_replicate, List.length_cons]
  omega

def parseFrame (input : Message) : Option (Message × Message) := do
  let (n, suffix) ← readUnary input
  takeExact n suffix

@[simp] theorem parseFrame_append (word tail : Message) :
    parseFrame (frame word ++ tail) = some (word, tail) := by
  simp [frame, parseFrame, List.append_assoc]

def encodeVertex {h : ℕ} (v : Fin h) : Message :=
  List.replicate v.val true ++ false :: List.replicate (h - (v.val + 1)) false

@[simp] theorem encodeVertex_length {h : ℕ} (v : Fin h) : (encodeVertex v).length = h := by
  simp only [encodeVertex, List.length_append, List.length_replicate, List.length_cons]
  omega

def parseVertex (h : ℕ) (input : Message) : Option (Fin h × Message) := do
  let (word, tail) ← takeExact h input
  let (i, zeroes) ← readUnary word
  if hi : i < h then
    if zeroes = List.replicate (h - (i + 1)) false then some (⟨i, hi⟩, tail) else none
  else none

@[simp] theorem parseVertex_append {h : ℕ} (v : Fin h) (tail : Message) :
    parseVertex h (encodeVertex v ++ tail) = some (v, tail) := by
  have ht := takeExact_append (encodeVertex v) tail
  rw [encodeVertex_length] at ht
  unfold parseVertex
  rw [ht]
  simp [encodeVertex, v.isLt]

def encodeVector {α : Type} (enc : α → Message) : {n : ℕ} → (Fin n → α) → Message
  | 0, _ => []
  | _ + 1, v => enc (v 0) ++ encodeVector enc (Fin.tail v)

def parseVector {α : Type} (parser : Message → Option (α × Message)) :
    (n : ℕ) → Message → Option ((Fin n → α) × Message)
  | 0, rest => some (Fin.elim0, rest)
  | n + 1, input => do
    let (a, rest) ← parser input
    let (as, tail) ← parseVector parser n rest
    pure (Fin.cons a as, tail)

theorem parseVector_append {α : Type} (enc : α → Message)
    (parser : Message → Option (α × Message))
    (step : ∀ a tail, parser (enc a ++ tail) = some (a, tail))
    {n : ℕ} (v : Fin n → α) (tail : Message) :
    parseVector parser n (encodeVector enc v ++ tail) = some (v, tail) := by
  induction n with
  | zero =>
    have hv : v = Fin.elim0 := Subsingleton.elim _ _
    subst v
    rfl
  | succ n ih =>
    simp [encodeVector, parseVector, List.append_assoc, step, ih, Fin.cons_self_tail]

theorem encodeVector_length {α : Type} (enc : α → Message) {n : ℕ} (v : Fin n → α) :
    (encodeVector enc v).length = ∑ i, (enc (v i)).length := by
  induction n with
  | zero => simp [encodeVector]
  | succ n ih =>
    rw [encodeVector, List.length_append, ih, Fin.sum_univ_succ]
    rfl

private def inverseImage {h : ℕ} (f : Fin h → Fin h) (y : Fin h) : Fin h :=
  ((List.finRange h).find? (fun x => f x == y)).getD y

private theorem inverseImage_right {h : ℕ} {f : Fin h → Fin h}
    (hf : Function.Surjective f) (y : Fin h) : f (inverseImage f y) = y := by
  unfold inverseImage
  cases hx : (List.finRange h).find? (fun x => f x == y) with
  | some x =>
    have hm : (f x == y) = true := List.find?_some (p := fun z => f z == y) hx
    exact beq_iff_eq.mp hm
  | none =>
    obtain ⟨x, rfl⟩ := hf y
    have hh := List.find?_eq_none.mp hx x (by simp : x ∈ List.finRange h)
    simp at hh

private def checkedPermutation {h : ℕ} (f : Fin h → Fin h) : Option (Relabeling h) :=
  if hf : ∀ x y : Fin h, f x = f y → x = y then
    let hfi : Function.Injective f := fun _ _ hxy => hf _ _ hxy
    let right := inverseImage_right (Finite.surjective_of_injective hfi)
    some { toFun := f
           invFun := inverseImage f
           left_inv := fun x => hfi (right (f x))
           right_inv := right }
  else none

@[simp] private theorem checkedPermutation_coe {h : ℕ} (π : Relabeling h) :
    checkedPermutation (⇑π) = some π := by
  have hf : ∀ x y : Fin h, π x = π y → x = y := fun _ _ hh => π.injective hh
  unfold checkedPermutation
  rw [dite_eq_left hf]
  apply congrArg some
  apply Equiv.ext
  intro x
  rfl

private def edgeVector {h : ℕ} {α : Type} (entry : Edge h → α)
    (i : Fin (edgeOrder h).length) : α := entry ((edgeOrder h).get i)

private def restoreEdges {h : ℕ} {α : Type} (v : Fin (edgeOrder h).length → α)
    (e : Edge h) : α :=
  v ⟨(edgeOrder h).idxOf e, List.idxOf_lt_length_of_mem (mem_edgeOrder e)⟩

@[simp] private theorem restoreEdges_edgeVector {h : ℕ} {α : Type} (f : Edge h → α) :
    restoreEdges (edgeVector f) = f := by
  funext e
  unfold restoreEdges edgeVector
  congr 1
  exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_edgeOrder e))

private def encodeMarked : Option Message → Message
  | none => [false]
  | some word => true :: frame word

private def parseMarked : Message → Option (Option Message × Message)
  | [] => none
  | false :: tail => some (none, tail)
  | true :: tail => (parseFrame tail).map fun (word, rest) => (some word, rest)

@[simp] private theorem parseMarked_append (entry : Option Message) (tail : Message) :
    parseMarked (encodeMarked entry ++ tail) = some (entry, tail) := by
  cases entry <;> simp [parseMarked, encodeMarked]

private def cycleEntries {h : ℕ} (answer : CycleResponse h) (e : Edge h) : Option Message :=
  if he : e ∈ answer.cycle then some (answer.witness ⟨e, he⟩) else none

private def cycleFromEntries {h : ℕ} (entries : Edge h → Option Message) : CycleResponse h where
  cycle := Finset.univ.filter fun e => (entries e).isSome
  witness e := (entries e.val).get (by simpa using (Finset.mem_filter.mp e.property).2)

private theorem cycleEntries_roundtrip {h : ℕ} (entries : Edge h → Option Message) (e : Edge h) :
    cycleEntries (cycleFromEntries entries) e = entries e := by
  unfold cycleEntries
  split
  next he =>
    have hh : (entries e).isSome := (Finset.mem_filter.mp he).2
    change some ((entries e).get hh) = entries e
    exact Option.some_get hh
  next he =>
    cases hopt : entries e with
    | none => rfl
    | some w => exact False.elim (he (by simp [cycleFromEntries, hopt]))

private theorem cycleEntries_injective {h : ℕ} :
    Function.Injective (@cycleEntries h) := by
  intro x y he
  obtain ⟨C, wc⟩ := x
  obtain ⟨D, wd⟩ := y
  have hc : C = D := by
    ext e
    have hpoint := congrFun he e
    by_cases hC : e ∈ C <;> by_cases hD : e ∈ D <;>
      simp_all [cycleEntries]
  subst D
  congr 1
  funext e
  have hpoint := congrFun he e.val
  simpa [cycleEntries, e.property] using hpoint

@[simp] private theorem cycleFromEntries_cycleEntries {h : ℕ} (a : CycleResponse h) :
    cycleFromEntries (cycleEntries a) = a :=
  cycleEntries_injective (funext (cycleEntries_roundtrip (cycleEntries a)))

/-- The opening language follows the graph's public lexicographic schedule. -/
def encode {h : ℕ} : Response h → Message
  | .full a => false :: (encodeVector encodeVertex (⇑a.π) ++
      encodeVector frame (edgeVector a.witness))
  | .cycle a => true :: encodeVector encodeMarked (edgeVector (cycleEntries a))

theorem fullWire_length {h : ℕ} (answer : FullResponse h) :
    (encode (.full answer)).length = 1 + h ^ 2 +
      ∑ i : Fin (edgeOrder h).length, (2 * (answer.witness ((edgeOrder h).get i)).length + 1) := by
  simp only [encode, List.length_cons, List.length_append, encodeVector_length,
    encodeVertex_length, frame_length, edgeVector]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, pow_two]
  omega

theorem cycleWire_length {h : ℕ} (answer : CycleResponse h) :
    (encode (.cycle answer)).length = 1 + ∑ i : Fin (edgeOrder h).length,
      if he : (edgeOrder h).get i ∈ answer.cycle then
        2 * (answer.witness ⟨(edgeOrder h).get i, he⟩).length + 2 else 1 := by
  simp only [encode, List.length_cons, encodeVector_length, edgeVector]
  rw [Nat.add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : (edgeOrder h).get i ∈ answer.cycle
  · simp only [cycleEntries, dite_eq_left hi, encodeMarked, List.length_cons, frame_length]
  · simp only [cycleEntries, dite_eq_right hi, encodeMarked, List.length_cons, List.length_nil]

/-- The selected witness fields occur once for each edge in the cycle set. -/
theorem cycleWitnessCount {h : ℕ} (answer : CycleResponse h) :
    answer.edgesInOrder.length = answer.cycle.card := by
  have hn : answer.edgesInOrder.Nodup := (ProtocolCost.edgeOrder_nodup h).filter _
  have he : answer.edgesInOrder.toFinset = answer.cycle := by
    ext e
    simp [CycleResponse.edgesInOrder, mem_edgeOrder]
  rw [← List.toFinset_card_of_nodup hn, he]

/-- Degree two forces the selected edge count to equal the vertex count. -/
theorem validCycle_card {h : ℕ} {C : Cycle h} (hc : IsCycle C) : C.card = h := by
  let forward : Edge h ↪ Fin h × Fin h := ⟨Subtype.val, Subtype.val_injective⟩
  let backward : Edge h ↪ Fin h × Fin h :=
    ⟨fun e => e.val.swap, fun _ _ eq => Subtype.ext (congrArg Prod.swap eq)⟩
  let incidences := (Finset.univ : Finset (Fin h × Fin h)).filter fun p => adjacent C p.1 p.2
  have hnm : Disjoint (C.map forward) (C.map backward) := by
    apply Finset.disjoint_left.mpr
    intro p h₁ h₂
    obtain ⟨e₁, _, he₁⟩ := Finset.mem_map.mp h₁
    obtain ⟨e₂, _, he₂⟩ := Finset.mem_map.mp h₂
    have ha : p.1 < p.2 := he₁ ▸ e₁.property
    have hb : p.2 < p.1 := he₂ ▸ e₂.property
    exact ha.not_gt hb
  have hinc : incidences = C.map forward ∪ C.map backward := by
    ext p
    obtain ⟨u, v⟩ := p
    simp only [incidences, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro ha
      by_cases hv : u = v
      · simp [adjacent, hv] at ha
      · rw [adjacent, dite_eq_left hv] at ha
        rcases lt_or_gt_of_ne hv with huv | hvu
        · exact Or.inl (Finset.mem_map.mpr ⟨Edge.between u v hv, ha, by
            rw [Edge.between_of_lt huv]; rfl⟩)
        · exact Or.inr (Finset.mem_map.mpr ⟨Edge.between u v hv, ha, by
            rw [← Edge.between_swap u v hv, Edge.between_of_lt hvu]; rfl⟩)
    · intro he
      rcases he with he | he
      · obtain ⟨e, hc, he⟩ := Finset.mem_map.mp he
        change e.val = (u, v) at he
        have hfirst : e.val.1 = u := congrArg Prod.fst he
        have hsecond : e.val.2 = v := congrArg Prod.snd he
        rw [← hfirst, ← hsecond]
        simpa only [adjacent, dite_eq_left e.property.ne, Edge.between_endpoints] using hc
      · obtain ⟨e, hc, he⟩ := Finset.mem_map.mp he
        change e.val.swap = (u, v) at he
        have hfirst : e.val.swap.1 = u := congrArg Prod.fst he
        have hsecond : e.val.swap.2 = v := congrArg Prod.snd he
        rw [← hfirst, ← hsecond]
        have hne := e.property.ne
        simpa only [adjacent, Prod.fst_swap, Prod.snd_swap, dite_eq_left hne.symm,
          Edge.between_swap _ _ hne, Edge.between_endpoints] using hc
  have hsum : incidences.card = ∑ u, (neighbors C u).card := by
    simp only [incidences, neighbors, Finset.card_filter, Fintype.sum_prod_type]
  have hcount : 2 * C.card = h * 2 := by
    calc
      _ = incidences.card := by
        rw [hinc, Finset.card_union_of_disjoint hnm, Finset.card_map, Finset.card_map]
        omega
      _ = _ := by
        simpa only [hc.2.1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_id] using hsum
  omega

theorem validCycle_witnessCount {h : ℕ} (answer : CycleResponse h) (hc : IsCycle answer.cycle) :
    answer.edgesInOrder.length = h :=
  (cycleWitnessCount answer).trans (validCycle_card hc)

def parsePrefix (h : ℕ) : Message → Option (Response h × Message)
  | [] => none
  | false :: input => do
    let (images, rest) ← parseVector (parseVertex h) h input
    let π ← checkedPermutation images
    let (witness, tail) ← parseVector parseFrame (edgeOrder h).length rest
    pure (.full ⟨π, restoreEdges witness⟩, tail)
  | true :: input => do
    let (entry, tail) ← parseVector parseMarked (edgeOrder h).length input
    pure (.cycle (cycleFromEntries (restoreEdges entry)), tail)

@[simp] theorem parsePrefix_append {h : ℕ} (answer : Response h) (tail : Message) :
    parsePrefix h (encode answer ++ tail) = some (answer, tail) := by
  cases answer with
  | full a =>
    obtain ⟨π, witness⟩ := a
    simp [encode, parsePrefix, List.append_assoc,
      parseVector_append encodeVertex (parseVertex h) parseVertex_append,
      parseVector_append frame parseFrame parseFrame_append]
  | cycle a =>
    simp [encode, parsePrefix, parseVector_append encodeMarked parseMarked parseMarked_append]

/-- Parse exactly one response. Re-encoding enforces the unique canonical wire form. -/
def decode (h : ℕ) (word : Message) : Option (Response h) :=
  match parsePrefix h word with
  | some (answer, []) => if encode answer = word then some answer else none
  | _ => none

@[simp] theorem decode_encode {h : ℕ} (answer : Response h) :
    decode h (encode answer) = some answer := by
  have hs := parsePrefix_append answer []
  simp only [List.append_nil] at hs
  simp [decode, hs]

theorem encode_eq_of_decode {h : ℕ} {word : Message} {answer : Response h}
    (hd : decode h word = some answer) : encode answer = word := by
  unfold decode at hd
  split at hd
  next candidate he =>
    split at hd
    · obtain rfl := Option.some.inj hd
      assumption
    · contradiction
  next => contradiction

theorem decode_eq_some_iff {h : ℕ} {word : Message} {answer : Response h} :
    decode h word = some answer ↔ word = encode answer :=
  ⟨fun h => (encode_eq_of_decode h).symm, fun h => h ▸ decode_encode answer⟩

theorem decode_exact_length {h : ℕ} {word : Message} {answer : Response h}
    (hd : decode h word = some answer) : word.length = (encode answer).length :=
  congrArg List.length (decode_eq_some_iff.mp hd)

theorem decode_rejects_trailing {h : ℕ} (answer : Response h) {tail : Message}
    (nonempty : tail ≠ []) : decode h (encode answer ++ tail) = none := by
  cases tail with
  | nil => contradiction
  | cons b tail => simp [decode]

def checkWire {h : ℕ} (P : BitProtocol) (n : ℕ) (G : Graph h) (t : Commitments h)
    (challenge : Bool) (word : Message) : Bool :=
  check P n G t challenge (decode h word)

theorem perfectCompleteness {h : ℕ} (P : BitProtocol) (correct : PerfectlyCorrect P) (n : ℕ)
    {G : Graph h} {C : Cycle h} (hc : IsCycle C) (hw : Contains G C) (π : Relabeling h)
    (s : Edge h → Bits (P.senderCoins n)) (r : Edge h → Bits (P.receiverCoins n)) :
    checkWire P n G (honestCommit P n G π s r) false
      (encode (.full (honestFullResponse P n G π s r))) = true ∧
    checkWire P n G (honestCommit P n G π s r) true
      (encode (.cycle (honestCycleResponse P n G π C s r))) = true := by
  simpa only [checkWire, decode_encode] using
    HamiltonianProtocol.perfectCompleteness P correct n hc hw π s r

theorem verify_rejects_trailing {h : ℕ} (P : BitProtocol) (n : ℕ) (G : Graph h)
    (t : Commitments h) (b : Bool) (answer : Response h) {tail : Message}
    (ht : tail ≠ []) : checkWire P n G t b (encode answer ++ tail) = false := by
  rw [checkWire, decode_rejects_trailing answer ht]
  cases b <;> rfl

/-- Conflict extraction starts from arbitrary accepted wire strings. -/
theorem oppositeOpenings_of_jointAcceptance {h : ℕ} (P : BitProtocol) (n : ℕ)
    {G : Graph h} (hfalse : ¬ Hamiltonian G) (t : Commitments h)
    (word₀ word₁ : Message) (ha : checkWire P n G t false word₀ = true)
    (hb : checkWire P n G t true word₁ = true) :
    ∃ (full : FullResponse h) (cycle : CycleResponse h) (e : ↥cycle.cycle),
      word₀ = encode (.full full) ∧ word₁ = encode (.cycle cycle) ∧
      relabelGraph full.π G e.val = false ∧
      P.verify n (t e.val) false (full.witness e.val) = true ∧
      P.verify n (t e.val) true (cycle.witness e) = true := by
  unfold checkWire at ha hb
  cases h₀ : decode h word₀ with
  | none => simp [h₀, check] at ha
  | some a =>
    cases a with
    | cycle c => simp [h₀, check] at ha
    | full full =>
      cases h₁ : decode h word₁ with
      | none => simp [h₁, check] at hb
      | some b =>
        cases b with
        | full c => simp [h₁, check] at hb
        | cycle cycle =>
          obtain ⟨e, hc, hfull, hcycle⟩ := HamiltonianProtocol.oppositeOpenings_of_jointAcceptance
            P n hfalse t full cycle (by simpa [h₀, check] using ha) (by simpa [h₁, check] using hb)
          exact ⟨full, cycle, e, decode_eq_some_iff.mp h₀, decode_eq_some_iff.mp h₁,
            hc, hfull, hcycle⟩

end OwfCommit.GraphWire
