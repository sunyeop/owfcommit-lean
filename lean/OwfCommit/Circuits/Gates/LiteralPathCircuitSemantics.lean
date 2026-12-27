import OwfCommit.Circuits.Gates.LiteralGateLanguage

/-! Bounded reachability for the literal gate-stream graph. A vertex is a
parser state together with the number of input bits already consumed. -/
namespace OwfCommit.LiteralPathCircuitSemantics

open LiteralGateLanguage

abbrev Vertex (m S : ℕ) := Fin (m+1) × Fin S
abbrev Occurrence {S : ℕ} (m : ℕ) (edges : List (Edge (Fin S))) :=
  Fin (m+1) × Fin edges.length

def edgeAt {m S : ℕ} (edges : List (Edge (Fin S))) (o : Occurrence m edges) : Edge (Fin S) :=
  edges[o.2.val]'o.2.isLt

def source {m S : ℕ} (edges : List (Edge (Fin S))) (o : Occurrence m edges) : Vertex m S :=
  (o.1, (edgeAt edges o).source)

def target {m S : ℕ} (edges : List (Edge (Fin S))) (o : Occurrence m edges) : Option (Vertex m S) :=
  if h : o.1.val+(edgeAt edges o).label.length ≤ m then
    some (⟨o.1.val+(edgeAt edges o).label.length,by omega⟩,(edgeAt edges o).target)
  else none

theorem target_position {m S : ℕ} {edges : List (Edge (Fin S))} {o : Occurrence m edges}
    {v : Vertex m S} (ends : target edges o = some v) :
    v.1.val = o.1.val+(edgeAt edges o).label.length ∧ v.2 = (edgeAt edges o).target := by
  unfold target at ends
  split at ends
  · cases Option.some.inj ends
    exact ⟨rfl,rfl⟩
  · cases ends

def occurrences {S : ℕ} (m : ℕ) (edges : List (Edge (Fin S))) : List (Occurrence m edges) :=
  (List.finRange (m+1)).flatMap fun p => (List.finRange edges.length).map (p, ·)

@[simp] theorem occurrence_mem {m S : ℕ} (edges : List (Edge (Fin S))) (o : Occurrence m edges) :
    o ∈ occurrences m edges := by
  rcases o with ⟨p,i⟩
  exact List.mem_flatMap.mpr ⟨p,List.mem_finRange _,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩⟩

@[simp] theorem occurrences_length {S : ℕ} (m : ℕ) (edges : List (Edge (Fin S))) :
    (occurrences m edges).length = (m+1)*edges.length := by
  have length (ps : List (Fin (m+1))) :
      (ps.flatMap fun p => (List.finRange edges.length).map (p, ·)).length =
        ps.length*edges.length := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp [List.flatMap_cons,ih,Nat.add_mul,Nat.add_comm]
  simpa only [occurrences,List.length_finRange] using length (List.finRange (m+1))

def live {m S : ℕ} (edges : List (Edge (Fin S))) (present data : Bits m)
    (o : Occurrence m edges) : Bool :=
  (List.finRange (edgeAt edges o).label.length).all fun j =>
    if h : o.1.val+j.val < m then
      present ⟨o.1.val+j.val,h⟩ &&
        (data ⟨o.1.val+j.val,h⟩ == (edgeAt edges o).label[j.val]'j.isLt)
    else false

theorem live_eq {m S : ℕ} (edges : List (Edge (Fin S))) (present data : Bits m)
    (o : Occurrence m edges) :
    live edges present data o = true ↔
      ∀ j : Fin (edgeAt edges o).label.length, ∃ h : o.1.val+j.val < m,
        present ⟨o.1.val+j.val,h⟩ = true ∧
        data ⟨o.1.val+j.val,h⟩ = (edgeAt edges o).label[j.val]'j.isLt := by
  simp only [live,List.all_eq_true]
  constructor
  · intro matchBits j
    specialize matchBits j (List.mem_finRange _)
    split at matchBits
    · rename_i h
      rw [Bool.and_eq_true] at matchBits
      exact ⟨h,matchBits.1,beq_iff_eq.mp matchBits.2⟩
    · contradiction
  · intro matchBits j _
    obtain ⟨h,p,d⟩ := matchBits j
    simp [h,p,d]

def seed (m : ℕ) {S : ℕ} (start : Fin S) (v : Vertex m S) : Bool :=
  decide (v = (0,start))

def advance {m S : ℕ} (edges : List (Edge (Fin S))) (start : Fin S) (present data : Bits m)
    (reached : Vertex m S → Bool) (v : Vertex m S) : Bool :=
  seed m start v || (occurrences m edges).any (fun o =>
    decide (target edges o = some v) && (live edges present data o && reached (source edges o)))

/-- A path of exactly the stated number of actual matching occurrences. -/
inductive GridPath {m S : ℕ} (edges : List (Edge (Fin S))) (start : Fin S)
    (present data : Bits m) : ℕ → Vertex m S → Prop
  | nil : GridPath edges start present data 0 (0,start)
  | snoc {n : ℕ} {o : Occurrence m edges} {v : Vertex m S} :
      GridPath edges start present data n (source edges o) →
      live edges present data o = true →
      target edges o = some v →
      GridPath edges start present data (n+1) v

theorem advance_iterate_iff {m S : ℕ} (edges : List (Edge (Fin S))) (start : Fin S)
    (present data : Bits m) (fuel : ℕ) (v : Vertex m S) :
    ((advance edges start present data)^[fuel] (seed m start)) v = true ↔
      ∃ k ≤ fuel, GridPath edges start present data k v := by
  induction fuel generalizing v with
  | zero =>
    simp only [Function.iterate_zero_apply, seed, decide_eq_true_eq]
    constructor
    · rintro rfl
      exact ⟨0,le_rfl,.nil⟩
    · rintro ⟨k,h,path⟩
      obtain rfl : k = 0 := Nat.eq_zero_of_le_zero h
      cases path
      rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply']
    simp only [advance, Bool.or_eq_true, seed, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
      occurrence_mem, true_and]
    constructor
    · rintro (rfl | ⟨o,ends,read,earlier⟩)
      · exact ⟨0,Nat.zero_le _,.nil⟩
      · obtain ⟨k,bound,path⟩ := (ih (source edges o)).mp earlier
        exact ⟨k+1,Nat.succ_le_succ bound,.snoc path read ends⟩
    · rintro ⟨k,bound,path⟩
      cases path with
      | nil => exact Or.inl rfl
      | snoc before read ends =>
        exact Or.inr ⟨_,ends,read,(ih _).mpr ⟨_,Nat.le_of_succ_le_succ bound,before⟩⟩

/-- Nonempty labels bound the number of occurrences by the final bit position. -/
theorem gridPath_length {m S : ℕ} {edges : List (Edge (Fin S))}
    (positive : ∀ e ∈ edges, e.label ≠ []) {start : Fin S} {present data : Bits m}
    {k : ℕ} {v : Vertex m S} (path : GridPath edges start present data k v) : k ≤ v.1.val := by
  induction path with
  | nil => exact Nat.zero_le _
  | @snoc k o v _ read ends ih =>
    have whereAt := (target_position ends).1
    have mem : edgeAt edges o ∈ edges := List.getElem_mem o.2.isLt
    have len : 0 < (edgeAt edges o).label.length := List.length_pos_iff.mpr (positive _ mem)
    change k ≤ o.1.val at ih
    omega

/-- The public input width is enough rounds to find every legal path. -/
theorem reach_iff_gridPath {m S : ℕ} (edges : List (Edge (Fin S)))
    (positive : ∀ e ∈ edges, e.label ≠ []) (start : Fin S) (present data : Bits m) (v : Vertex m S) :
    ((advance edges start present data)^[m] (seed m start)) v = true ↔
      ∃ k, GridPath edges start present data k v := by
  rw [advance_iterate_iff]
  constructor
  · rintro ⟨k,_,p⟩
    exact ⟨k,p⟩
  · rintro ⟨k,p⟩
    exact ⟨k,(gridPath_length positive p).trans (Nat.le_of_lt_succ v.1.isLt),p⟩

/-- Separate the actual input length from the data in its padded register. -/
def listPresent (m : ℕ) (input : List Bool) : Bits m := fun i => decide (i.val < input.length)

def listData (m : ℕ) (input : List Bool) : Bits m := fun i => input[i.val]?.getD false

theorem present_width_iff {m : ℕ} (input : List Bool) (fits : input.length ≤ m) (pos : Fin (m+1)) :
    (∀ j : Fin m, listPresent m input j = decide (j.val < pos.val)) ↔ input.length = pos.val := by
  constructor
  · intro eq
    rcases lt_trichotomy input.length pos.val with h | h | h
    · have inside : input.length < m := by have := pos.isLt; omega
      have impossible := eq ⟨input.length,inside⟩
      simp [listPresent,h] at impossible
    · exact h
    · have inside : pos.val < m := h.trans_le fits
      have impossible := eq ⟨pos.val,inside⟩
      simp [listPresent,h] at impossible
  · intro h j
    simp [listPresent,h]

theorem live_iff_prefix {m S : ℕ} (edges : List (Edge (Fin S))) (input : List Bool)
    (fits : input.length ≤ m) (o : Occurrence m edges) :
    live edges (listPresent m input) (listData m input) o = true ↔
      (edgeAt edges o).label <+: input.drop o.1.val := by
  rw [live_eq,List.prefix_iff_getElem?]
  constructor
  · intro matching j hj
    obtain ⟨inside,present,same⟩ := matching ⟨j,hj⟩
    have read : o.1.val+j < input.length := of_decide_eq_true present
    rw [List.getElem?_drop,List.getElem?_eq_getElem read]
    simp only [listData,List.getElem?_eq_getElem read,Option.getD_some] at same
    exact congrArg some same
  · intro starts j
    have found := starts j.val j.isLt
    rw [List.getElem?_drop] at found
    obtain ⟨read,same⟩ := List.getElem?_eq_some_iff.mp found
    refine ⟨read.trans_le fits,?_,?_⟩
    · exact decide_eq_true read
    · simp only [listData,found,Option.getD_some]

private theorem grid_sound {m S : ℕ} {edges : List (Edge (Fin S))} {start : Fin S}
    {input : List Bool} (fits : input.length ≤ m) {k : ℕ} {v : Vertex m S}
    (p : GridPath edges start (listPresent m input) (listData m input) k v) :
    Path edges start v.2 (input.take v.1.val) := by
  induction p with
  | nil => exact Path.nil start
  | @snoc k o v _ read ends ih =>
    let e := edgeAt edges o
    have mem : e ∈ edges := List.getElem_mem o.2.isLt
    have head := (live_iff_prefix edges input fits o).mp read
    have slice : (input.drop o.1.val).take e.label.length = e.label :=
      (List.prefix_iff_eq_take.mp head).symm
    have here : Path edges e.source e.target e.label := by
      simpa only [List.append_nil] using Path.cons mem (Path.nil e.target)
    obtain ⟨pos,state⟩ := target_position ends
    rw [pos,state,List.take_add,slice]
    exact Path.append ih here

private theorem grid_continue {m S : ℕ} {edges : List (Edge (Fin S))} {start before finish : Fin S}
    {input word : List Bool} (fits : input.length ≤ m)
    (p : Path edges before finish word) (atPos : Fin (m+1)) {k : ℕ}
    (prior : GridPath edges start (listPresent m input) (listData m input) k (atPos,before))
    (remaining : word <+: input.drop atPos.val) :
    ∃ last : Fin (m+1), ∃ n,
      last.val = atPos.val+word.length ∧
      GridPath edges start (listPresent m input) (listData m input) n (last,finish) := by
  induction p generalizing atPos k with
  | nil => exact ⟨atPos,k,by simp,prior⟩
  | @cons e v rest mem path ih =>
    obtain ⟨idx,idxLt,same⟩ := List.mem_iff_getElem.mp mem
    let o : Occurrence m edges := (atPos,⟨idx,idxLt⟩)
    have eAt : edgeAt edges o = e := same
    have pref : e.label <+: input.drop atPos.val :=
      (List.prefix_append e.label rest).trans remaining
    have labelFits : e.label.length ≤ (input.drop atPos.val).length := pref.length_le
    rw [List.length_drop] at labelFits
    have inside : atPos.val+e.label.length ≤ m := by have := atPos.isLt; omega
    let mid : Fin (m+1) := ⟨atPos.val+e.label.length,by omega⟩
    have begins : source edges o = (atPos,e.source) := by simp [source,o,eAt]
    have ends : target edges o = some (mid,e.target) := by simp [target,o,eAt,inside,mid]
    have read : live edges (listPresent m input) (listData m input) o = true := by
      apply (live_iff_prefix edges input fits o).mpr
      exact eAt ▸ pref
    have middle : GridPath edges start (listPresent m input) (listData m input) (k+1) (mid,e.target) :=
      .snoc (begins ▸ prior) read ends
    have suffix : rest <+: input.drop mid.val := by
      obtain ⟨later,same⟩ := remaining
      rw [show mid.val = atPos.val+e.label.length from rfl,← List.drop_drop,← same,List.append_assoc,
        List.drop_left]
      exact List.prefix_append _ _
    obtain ⟨last,n,length,reached⟩ := ih mid middle suffix
    refine ⟨last,n,?_,reached⟩
    simpa only [mid,List.length_append,Nat.add_assoc] using length

/-- At the exact input endpoint, the Boolean computation recognizes the
existing segmented path relation on the original, unpadded byte list. -/
theorem endpoint_iff_path {m S : ℕ} (edges : List (Edge (Fin S)))
    (positive : ∀ e ∈ edges, e.label ≠ []) (start finish : Fin S) (input : List Bool)
    (fits : input.length ≤ m) :
    ((advance edges start (listPresent m input) (listData m input))^[m] (seed m start))
      (⟨input.length,by omega⟩,finish) = true ↔ Path edges start finish input := by
  rw [reach_iff_gridPath edges positive]
  constructor
  · rintro ⟨k,path⟩
    simpa only [List.take_of_length_le le_rfl] using grid_sound fits path
  · intro path
    have starts : input <+: input.drop (0 : Fin (m+1)).val := by simp
    obtain ⟨last,k,len,reached⟩ := grid_continue fits path 0 GridPath.nil starts
    have endPos : last = (⟨input.length,by omega⟩ : Fin (m+1)) := Fin.ext (by simpa using len)
    exact ⟨k,endPos ▸ reached⟩

end OwfCommit.LiteralPathCircuitSemantics
