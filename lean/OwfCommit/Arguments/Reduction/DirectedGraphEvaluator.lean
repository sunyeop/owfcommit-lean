import OwfCommit.Arguments.Graph.DirectedHamiltonian

/-! Adjacency of a port-expanded directed adjacency table can be read
directly from the two endpoint addresses and at most one raw table bit. -/
namespace OwfCommit.DirectedGraphEvaluator

open ArgumentReduction DirectedHamiltonian HamiltonianProtocol

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

def inputLength (k : ℕ) : ℕ := k+1+(k+1)*(k+1)

def internal (u v : ℕ) : Bool :=
  decide (u / 3 = v / 3 ∧
    ((u % 3 = 1 ∧ (v % 3 = 0 ∨ v % 3 = 2)) ∨
      (v % 3 = 1 ∧ (u % 3 = 0 ∨ u % 3 = 2))))

/-- A malformed word decodes to a single edgeless old vertex. Its two
internal path edges are also present for every well-formed word. -/
def base (u v : ℕ) : Bool := decide (u < 3 ∧ v < 3) && internal u v

/-- The optional address is relative to the raw input, including its
terminated unary prefix. Cross edges are oriented from phase two to zero. -/
def arcAddress (k u v : ℕ) : Option ℕ :=
  if u % 3 = 2 ∧ v % 3 = 0 then some (k+1+(u/3)*(k+1)+v/3)
  else if v % 3 = 2 ∧ u % 3 = 0 then some (k+1+(v/3)*(k+1)+u/3)
  else none

/-- `some none` selects a further internal edge. `some (some i)`
selects an input bit. `none` leaves the fallback value unchanged. -/
def lookup (k u v : ℕ) : Option (Option ℕ) :=
  if u < Expanded k ∧ v < Expanded k then
    if internal u v && !base u v then some none else (arcAddress k u v).map some
  else none

def read (word : Message) (i : ℕ) : Bool := word[i]?.getD false

def applyLookup (word : Message) (choice : Option (Option ℕ)) : Bool :=
  choice.elim false (fun found => found.elim true (read word))

def answer (word : Message) (u v : ℕ) : Bool :=
  let add := match GraphWire.readUnary word with
    | some (k,table) => if table.length = (k+1)*(k+1) then applyLookup word (lookup k u v) else false
    | none => false
  xor (base u v) add

theorem lookup_address_bounds {k u v i : ℕ} (h : lookup k u v = some (some i)) :
    k < i ∧ i < inputLength k := by
  unfold lookup at h
  split at h
  next fit =>
    unfold Expanded at fit
    have first : u/3 < k+1 := by omega
    have second : v/3 < k+1 := by omega
    split at h
    · cases h
    · unfold arcAddress at h
      split at h
      · simp only [Option.map_some,Option.some.injEq] at h
        subst i
        have bound := Nat.mul_le_mul_right (k+1) (show u/3 ≤ k by omega)
        unfold inputLength
        rw [show (k+1)*(k+1) = k*(k+1)+(k+1) by rw [Nat.add_mul,one_mul]]
        omega
      · split at h
        · simp only [Option.map_some,Option.some.injEq] at h
          subst i
          have bound := Nat.mul_le_mul_right (k+1) (show v/3 ≤ k by omega)
          unfold inputLength
          rw [show (k+1)*(k+1) = k*(k+1)+(k+1) by rw [Nat.add_mul,one_mul]]
          omega
        · cases h
  · cases h

private theorem readUnary_shape {word : Message} {k : ℕ} {rest : Message}
    (h : GraphWire.readUnary word = some (k,rest)) : word = List.replicate k true ++ false :: rest := by
  induction word generalizing k rest with
  | nil => cases h
  | cons b tail ih =>
    cases b
    · simp only [GraphWire.readUnary,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      rfl
    · cases hh : GraphWire.readUnary tail with
      | none => simp [GraphWire.readUnary,hh] at h
      | some pair =>
        obtain ⟨j,suffix⟩ := pair
        simp only [GraphWire.readUnary,hh,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        rw [ih hh,List.replicate_succ]
        rfl

theorem wellFormed_iff (word : Message) (k : ℕ) :
    (∃ table, GraphWire.readUnary word = some (k,table) ∧ table.length = (k+1)*(k+1)) ↔
      word.length = inputLength k ∧ ∃ tail, word = List.replicate k true ++ false :: tail := by
  constructor
  · rintro ⟨table,reads,length⟩
    have shape := readUnary_shape reads
    exact ⟨by rw [shape]; simp [inputLength,length]; omega, table,shape⟩
  · rintro ⟨length,tail,shape⟩
    refine ⟨tail,shape ▸ GraphWire.readUnary_prefix k tail,?_⟩
    rw [shape,List.length_append,List.length_replicate,List.length_cons,inputLength] at length
    omega

open private OwfCommit.DirectedHamiltonian.arcsFrom OwfCommit.DirectedHamiltonian.edge_expand
  from OwfCommit.Arguments.Graph.DirectedHamiltonian

private theorem row_val {k : ℕ} (u : Fin (Expanded k)) : (row u).val = u.val/3 := rfl
private theorem phase_val {k : ℕ} (u : Fin (Expanded k)) : (phase u).val = u.val%3 := rfl

private theorem tableBit (k : ℕ) (table : Message) (u v : Fin (Expanded k)) :
    OwfCommit.DirectedHamiltonian.arcsFrom (k := k) table (row u) (row v) =
      read (List.replicate k true ++ false :: table) (k+1+(u.val/3)*(k+1)+v.val/3) := by
  rw [OwfCommit.DirectedHamiltonian.arcsFrom,scanArc_result]
  unfold read
  change table[v.val/3 + (k+1)*(u.val/3)]?.getD false =
    (List.replicate k true ++ false :: table)[k+1+(u.val/3)*(k+1)+v.val/3]?.getD false
  let header := List.replicate k true ++ [false]
  have hlen : header.length = k+1 := by simp [header]
  rw [show List.replicate k true ++ false :: table = header ++ table by simp [header],
    List.getElem?_append_right (by omega),hlen]
  congr 2
  rw [Nat.mul_comm (u.val/3)]
  omega

private theorem adj_coordinates {k : ℕ} (G : Digraph k) (u v : Fin (Expanded k)) :
    Adj G u v ↔ internal u.val v.val = true ∨
      (u.val % 3 = 2 ∧ v.val % 3 = 0 ∧ G (row u) (row v) = true) ∨
      (v.val % 3 = 2 ∧ u.val % 3 = 0 ∧ G (row v) (row u) = true) := by
  simp [Adj,internal,Fin.ext_iff,row_val,phase_val]

private theorem base_inside {k : ℕ} {u v : ℕ} (h : base u v = true) :
    u < Expanded k ∧ v < Expanded k := by
  simp only [base,Bool.and_eq_true,decide_eq_true_eq] at h
  unfold Expanded
  omega

private theorem port_output (k : ℕ) (table : Message) (u v : Fin (Expanded k)) :
    xor (base u.val v.val)
      (applyLookup (List.replicate k true ++ false :: table) (lookup k u.val v.val)) =
    decide (Adj (OwfCommit.DirectedHamiltonian.arcsFrom table) u v) := by
  have inRange : u.val < Expanded k ∧ v.val < Expanded k := ⟨u.isLt,v.isLt⟩
  rw [lookup,ite_eq_left inRange]
  by_cases uv : u.val % 3 = 2 ∧ v.val % 3 = 0
  · have off : internal u.val v.val = false := by simp [internal,uv.1,uv.2]
    simp [off,arcAddress,uv.1,uv.2,applyLookup,base]
    rw [← tableBit k table u v]
    apply Bool.eq_iff_iff.mpr
    simp [adj_coordinates,off,uv.1,uv.2]
  · by_cases vu : v.val % 3 = 2 ∧ u.val % 3 = 0
    · have off : internal u.val v.val = false := by simp [internal,vu.1,vu.2]
      simp [off,arcAddress,vu.1,vu.2,applyLookup,base]
      rw [← tableBit k table v u]
      apply Bool.eq_iff_iff.mpr
      simp [adj_coordinates,off,vu.1,vu.2]
    · have h : decide (Adj (OwfCommit.DirectedHamiltonian.arcsFrom table) u v) = internal u.val v.val := by
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq,adj_coordinates]
        exact ⟨fun o => o.elim id (fun t => t.elim (fun h => (uv ⟨h.1,h.2.1⟩).elim)
          (fun h => (vu ⟨h.1,h.2.1⟩).elim)),Or.inl⟩
      rw [h]
      simp only [arcAddress,uv,vu,ite_false,Option.map_none]
      cases hi : internal u.val v.val <;> cases hr : decide (u.val < 3 ∧ v.val < 3) <;>
        simp [base,hi,hr,applyLookup]

private def bitOn {k : ℕ} (G : Digraph k) (u v : ℕ) : Bool :=
  if hu : u < Expanded k then
    if hv : v < Expanded k then decide (Adj G ⟨u,hu⟩ ⟨v,hv⟩) else false
  else false

def targetBit (word : Message) (u v : ℕ) : Bool := bitOn (decodeGraph word).2 u v

private theorem port_output_nat (k : ℕ) (table : Message) (u v : ℕ) :
    xor (base u v) (applyLookup (List.replicate k true ++ false :: table) (lookup k u v)) =
      bitOn (OwfCommit.DirectedHamiltonian.arcsFrom (k := k) table) u v := by
  by_cases hu : u < Expanded k <;> by_cases hv : v < Expanded k
  · exact (port_output k table ⟨u,hu⟩ ⟨v,hv⟩).trans (by simp [bitOn,hu,hv])
  all_goals
    have no : ¬ (u < Expanded k ∧ v < Expanded k) := by simp [hu,hv]
    have off : base u v = false := Bool.eq_false_iff.mpr (fun h => no (base_inside (k := k) h))
    simp [off,lookup,bitOn,hu,hv,applyLookup]

private theorem base_bitOn (u v : ℕ) : base u v = bitOn (fun _ _ : Fin 1 => false) u v := by
  have three : Expanded 0 = 3 := rfl
  by_cases hu : u < Expanded 0 <;> by_cases hv : v < Expanded 0
  · have h : decide (Adj (fun _ _ : Fin 1 => false) ⟨u,hu⟩ ⟨v,hv⟩) = internal u v := by
      apply Bool.eq_iff_iff.mpr
      simp [adj_coordinates]
    have small : u < 3 ∧ v < 3 := three ▸ And.intro hu hv
    simp [base,small,bitOn,h]
  all_goals
    simp [base,bitOn,hu,hv,← three]

theorem answer_eq (word : Message) (u v : ℕ) : answer word u v = targetBit word u v := by
  unfold answer targetBit
  cases h : GraphWire.readUnary word with
  | none =>
    have dd : decodeGraph word = ⟨0, fun _ _ => false⟩ := by
      unfold decodeGraph
      rw [scanUnary_result,h]
    rw [dd]
    simpa using base_bitOn u v
  | some value =>
    obtain ⟨k,table⟩ := value
    by_cases length : table.length = (k+1)*(k+1)
    · have dd : decodeGraph word = ⟨k, OwfCommit.DirectedHamiltonian.arcsFrom table⟩ := by
        unfold decodeGraph
        rw [scanUnary_result,h]
        exact ite_eq_left length
      rw [dd]
      dsimp only
      rw [ite_eq_left length]
      rw [readUnary_shape h]
      exact port_output_nat k table u v
    · have dd : decodeGraph word = ⟨0, fun _ _ => false⟩ := by
        unfold decodeGraph
        rw [scanUnary_result,h]
        exact ite_eq_right length
      rw [dd]
      dsimp only
      rw [ite_eq_right length]
      simpa using base_bitOn u v

theorem answer_target (n : ℕ) (word : Message) (e : Edge (DirectedHamiltonian.reduction.target n word).vertices) :
    answer word e.val.1.val e.val.2.val = (DirectedHamiltonian.reduction.target n word).graph e := by
  rw [answer_eq]
  change bitOn (decodeGraph word).2 e.val.1.val e.val.2.val = expand (decodeGraph word).2 e
  have h₁ : e.val.1.val < Expanded (decodeGraph word).1 := e.val.1.isLt
  have h₂ : e.val.2.val < Expanded (decodeGraph word).1 := e.val.2.isLt
  rw [bitOn,dite_eq_left h₁,dite_eq_left h₂]
  rfl

end OwfCommit.DirectedGraphEvaluator
