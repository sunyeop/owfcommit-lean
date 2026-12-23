import V19ValidatedAdaptiveWord

/-! One starting state serves every possible declared width. Once the
unary header is consumed, transitions remain in the selected component. -/
namespace OwfCommit.V19DeclaredWidthValidator

open ClassicalInteraction V19LiteralGateLanguage V19SharedOpeningProgram
open V19LiteralBlockValidator (edges)
open V19GateStreamPaddingOpening (load)

abbrev states (m : ℕ) := (m+1)*5+1

def start (m : ℕ) : Fin (states m) := Fin.last _

def tag {m : ℕ} (q : Fin (m+1)) (v : Fin 5) : Fin (states m) := (finProdFinEquiv (q,v)).castSucc

private theorem tag_ne {m : ℕ} (q : Fin (m+1)) (v : Fin 5) : tag q v ≠ start m := Fin.castSucc_ne_last _

private theorem tag_inj {m : ℕ} {q r : Fin (m+1)} {u v : Fin 5} :
    tag q u = tag r v ↔ q=r ∧ u=v := by
  simp [tag,Prod.mk.injEq]

def entry {m : ℕ} (q : Fin (m+1)) (v : Fin 5) : Fin (states m) :=
  if v=0 then start m else tag q v

private def embed {m : ℕ} (q : Fin (m+1)) (e : Edge (Fin 5)) : Edge (Fin (states m)) :=
  ⟨entry q e.source,tag q e.target,e.label⟩

def graph (m minWidth : ℕ) : List (Edge (Fin (states m))) :=
  (List.finRange (m+1)).flatMap fun q => if minWidth ≤ q.val then (edges q.val).map (embed q) else []

private theorem member {m lower : ℕ} {e : Edge (Fin (states m))} :
    e ∈ graph m lower ↔ ∃ (q : Fin (m+1)) (a : Edge (Fin 5)), lower ≤ q.val ∧ a ∈ edges q.val ∧ embed q a = e := by
  simp only [graph,List.mem_flatMap,List.mem_finRange,true_and]
  constructor
  · rintro ⟨q,inside⟩
    split at inside
    · rename_i valid
      obtain ⟨a,ha,same⟩ := List.mem_map.mp inside
      exact ⟨q,a,valid,ha,same⟩
    · contradiction
  · rintro ⟨q,a,valid,ha,rfl⟩
    exact ⟨q,by rw [ite_eq_left valid]; exact List.mem_map.mpr ⟨a,ha,rfl⟩⟩

private theorem lift_path {m lower : ℕ} (q : Fin (m+1)) (valid : lower ≤ q.val) {a b : Fin 5} {l : Message}
    (p : Path (edges q.val) a b l) : Path (graph m lower) (entry q a) (entry q b) l := by
  induction p with
  | nil => exact .nil _
  | @cons e v rest inside _ ih =>
    have next : entry q e.target = tag q e.target := ite_eq_right (V19LiteralBlockValidator.target_ne_start inside)
    rw [next] at ih
    exact .cons (e := embed q e) (member.mpr ⟨q,e,valid,inside,rfl⟩) ih

private theorem untag {m lower : ℕ} {a b : Fin (states m)} {l : Message} (p : Path (graph m lower) a b l) :
    ∀ (q : Fin (m+1)) (v : Fin 5), a=tag q v → ∃ w, b=tag q w ∧ Path (edges q.val) v w l := by
  induction p with
  | nil => exact fun q v same => ⟨v,same,.nil _⟩
  | @cons e dest rest inside _ ih =>
    obtain ⟨r,u,_,hu,rfl⟩ := member.mp inside
    intro q v same
    change entry r u.source = tag q v at same
    unfold entry at same
    split at same
    · exact ((tag_ne q v) same.symm).elim
    · obtain ⟨rfl,hv⟩ := tag_inj.mp same
      subst v
      obtain ⟨w,endAt,path⟩ := ih r u.target rfl
      exact ⟨w,endAt,Path.cons hu path⟩

theorem accepted_iff {m lower : ℕ} {q : Fin (m+1)} {input : Message} :
    Path (graph m lower) (start m) (tag q 4) input ↔
      lower ≤ q.val ∧ ∃ b : V19GateStream.Block, V19GateStream.decode input = some b ∧ b.qubits=q.val := by
  constructor
  · intro p
    generalize ha : start m = a at p
    generalize hb : tag q 4 = b at p
    cases p with
    | nil => exact ((tag_ne q 4) (hb.trans ha.symm)).elim
    | @cons e dest rest inside follow =>
      obtain ⟨r,u,valid,hu,rfl⟩ := member.mp inside
      have hs : u.source = 0 := by
        change start m = entry r u.source at ha
        by_contra ne
        exact (tag_ne r _) ((ha.trans (ite_eq_right ne)).symm)
      obtain ⟨w,endAt,tail⟩ := untag follow r u.target rfl
      obtain ⟨rq,h4⟩ := tag_inj.mp (hb.trans endAt)
      subst r
      subst w
      exact ⟨valid,V19LiteralBlockValidator.path_iff.mp (hs ▸ Path.cons hu tail)⟩
  · rintro ⟨valid,ok⟩
    exact (by simpa [entry] using lift_path q valid (V19LiteralBlockValidator.path_iff.mpr ok))

def finish {m : ℕ} (v : Fin (states m)) : Bool := (List.finRange (m+1)).any fun q => v == tag q 4

theorem load_iff (H : Hardware) (n d : ℕ) (query : Message) :
    (∃ L, load H n d query = some L) ↔
      ∃ out, H.gates.run n query = some out ∧ 2^Nat.clog 2 d = d ∧
        ∃ v, finish v = true ∧ Path (graph (H.gates.fuel n) (Nat.clog 2 d)) (start _) v out.output := by
  rw [V19ValidatedAdaptiveWord.load_iff_path]
  constructor
  · rintro ⟨out,q,ran,dim,lo,hi,path⟩
    let i : Fin (H.gates.fuel n+1) := ⟨q,by omega⟩
    refine ⟨out,ran,dim,tag i 4,?_,accepted_iff.mpr ⟨lo,V19LiteralBlockValidator.path_iff.mp path⟩⟩
    simpa [finish] using (show ∃ x, tag i 4 = tag x 4 from ⟨i,rfl⟩)
  · rintro ⟨out,ran,dim,v,accept,path⟩
    obtain ⟨q,same⟩ : ∃ q, v = tag q 4 := by simpa [finish] using accept
    subst v
    obtain ⟨lo,ok⟩ := accepted_iff.mp path
    exact ⟨out,q.val,ran,dim,lo,Nat.le_of_lt_succ q.isLt,V19LiteralBlockValidator.path_iff.mpr ok⟩

theorem labels {m lower : ℕ} {e : Edge (Fin (states m))} (h : e ∈ graph m lower) :
    e.label ≠ [] ∧ e.label.length ≤ 5+3*m := by
  obtain ⟨q,a,_,ha,rfl⟩ := member.mp h
  obtain ⟨pos,ub⟩ := V19LiteralBlockValidator.label_bounds ha
  change a.label ≠ [] ∧ _
  exact ⟨fun eq => by simp [eq] at pos,by change a.label.length ≤ _; have := q.isLt; omega⟩

theorem count (m lower : ℕ) : (graph m lower).length ≤ (m+1)*(4+3*(2*(3*m+m*m+m*(m*m)))) := by
  let bound := 4+3*(2*(3*m+m*m+m*(m*m)))
  have per (q : Fin (m+1)) : (if lower ≤ q.val then (edges q.val).map (embed q) else []).length ≤ bound := by
    split
    · rw [List.length_map]
      have cut : q.val ≤ m := Nat.le_of_lt_succ q.isLt
      apply (V19LiteralBlockValidator.count q.val).trans
      dsimp [bound]
      gcongr
    · simp
  have many (qs : List (Fin (m+1))) : (qs.flatMap fun q => if lower ≤ q.val then
      (edges q.val).map (embed q) else []).length ≤ qs.length*bound := by
    induction qs with
    | nil => simp
    | cons q rest ih =>
      simpa only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul,Nat.add_comm bound]
        using Nat.add_le_add (per q) ih
  simpa only [graph,List.length_finRange,bound] using many (List.finRange (m+1))

end OwfCommit.V19DeclaredWidthValidator
