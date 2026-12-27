import OwfCommit.Trees.NativeHonestTree
import OwfCommit.Extraction.NativeIHSource
import OwfCommit.Arguments.Permutations.PermutationDecoder

/-!
# Fixed random tapes for the two protocol phases

Disjoint blocks of a uniform tape realize independent choices for the tree and the two
fallback strings. The public tree shape fixes the order of the receiver's rows and the
replies read from its tape.
-/
namespace OwfCommit.NativeTape
open NativeHonestTree InteractiveHashing
open scoped Classical ENNReal

/-- A deterministic reader of a fixed finite number of honest coin bits. -/
structure Reader (X : Type) where
  width : ℕ
  read : Bits width → X

namespace Reader
variable {X Y Z : Type}

noncomputable def law (a : Reader X) := (PMF.uniformOfFintype (Bits a.width)).map a.read

def bits (n : ℕ) : Reader (Bits n) := ⟨n,id⟩
def pure (x : X) : Reader X := ⟨0, fun _ => x⟩
def map (f : X → Y) (a : Reader X) : Reader Y := ⟨a.width, f ∘ a.read⟩
def pair (a : Reader X) (b : Reader Y) : Reader (X × Y) where
  width := a.width + b.width
  read t := ((a.read ((TwoPhaseCommitment.splitTape _ _ t).1)), b.read ((TwoPhaseCommitment.splitTape _ _ t).2))

@[simp] theorem law_bits (n : ℕ) : (bits n).law = PMF.uniformOfFintype (Bits n) := PMF.map_id _
@[simp] theorem law_pure (x : X) : (pure x).law = PMF.pure x :=
  PMF.bind_const (PMF.uniformOfFintype (Bits 0)) (PMF.pure x)
@[simp] theorem law_map (f : X → Y) (a : Reader X) : (map f a).law = a.law.map f :=
  (PMF.map_comp a.read (PMF.uniformOfFintype (Bits a.width)) f).symm

theorem uniform_pair {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] :
    PMF.uniformOfFintype (A × B) = (PMF.uniformOfFintype A).bind fun a => (PMF.uniformOfFintype B).map (a,·) := by
  classical
  ext v
  obtain ⟨x,y⟩ := v
  have inner (a : A) : (PMF.uniformOfFintype B).map (a,·) (x,y) =
      if x = a then (PMF.uniformOfFintype B) y else 0 := by
    rw [PMF.map_apply,tsum_fintype]
    by_cases h : x = a <;> simp [h,Prod.mk.injEq]
  simp only [PMF.bind_apply,tsum_fintype,inner,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp [PMF.uniformOfFintype_apply,Fintype.card_prod,ENNReal.mul_inv]

theorem law_pair (a : Reader X) (b : Reader Y) :
    (pair a b).law = a.law.bind fun x => b.law.map (x,·) := by
  let e := TwoPhaseCommitment.splitTape a.width b.width
  let read := fun xy : Bits a.width × Bits b.width => (a.read xy.1,b.read xy.2)
  change (PMF.uniformOfFintype _).map (read ∘ e) = _
  rw [← PMF.map_comp,PermutationDecoder.map_uniform e,uniform_pair,PMF.map_bind]
  simp only [law, PMF.bind_map, PMF.map_comp, Function.comp_def,read]

def vec {X : Type} : (m : ℕ) → (Fin m → Reader X) → Reader (Fin m → X)
  | 0, _ => pure Fin.elim0
  | m+1, f => (pair (f 0) (vec m (fun i => f i.succ))).map fun p => Fin.cons p.1 p.2

theorem law_vec {X : Type} (m : ℕ) (f : Fin m → Reader X) :
    (vec m f).law = sampleTuple m (fun i => (f i).law) := by
  induction m with
  | zero => exact law_pure _
  | succ m ih =>
    simp only [vec,law_map,law_pair,PMF.map_bind,PMF.map_comp,ih,sampleTuple,Function.comp_def]

def seed (N : NodeSpec) : Reader NodeTape := (bits N.seedWidth).map fun s => ⟨N,s⟩

theorem law_seed (N : NodeSpec) : (seed N).law = sampleSeed N := by
  simp [seed,sampleSeed]

/-- Adjacent children, phases, and leaf values receive disjoint bit blocks. -/
def tree {n : ℕ} (sourceCode : Bits n → Message) : Shape → Reader TwoPhaseTape
  | .source id p q => ((bits n).pair ((seed p).pair (seed q))).map fun z =>
      .source id (sourceCode z.1) z.2.1 z.2.2
  | .parent id p q a ch => ((vec a (fun i => tree sourceCode (ch i))).pair ((seed p).pair (seed q))).map fun z =>
      .parent id z.2.1 z.2.2 a z.1

theorem law_tree {n : ℕ} (sourceCode : Bits n → Message) (s : Shape) :
    (tree sourceCode s).law = s.sample sourceCode := by
  induction s with
  | source id p q =>
    simp only [tree,law_map,law_pair,law_bits,law_seed,PMF.map_bind,PMF.map_comp,
      Function.comp_def,Shape.sample]
  | parent id p q a ch ih =>
    simp only [tree,law_map,law_pair,law_vec,law_seed,ih,PMF.map_bind,PMF.map_comp,
      Function.comp_def,Shape.sample]

def rowTape : (m k : ℕ) → Reader (Rows m k)
  | 0, _ => pure ()
  | m+1, k => (bits (k+m)).pair (rowTape m k)

theorem rowTape_law (k m : ℕ) : (rowTape m k).law = NativeIHSource.uniformRows k m := by
  induction m with
  | zero => exact law_pure _
  | succ m ih =>
    change ((bits (k+m)).pair (rowTape m k)).law = _
    exact (law_pair (bits (k+m)) (rowTape m k)).trans (by rw [law_bits,ih]; rfl)

def sender {n : ℕ} (code : Bits n → Message) (s : Shape) (rootWidth : ℕ) :=
  (tree code s).pair ((bits rootWidth).pair (bits rootWidth))

theorem sender_law {n : ℕ} (code : Bits n → Message) (s : Shape) (rootWidth : ℕ) :
    (sender code s rootWidth).law = (s.sample code).bind fun tree =>
      (PMF.uniformOfFintype (Bits rootWidth)).bind fun p =>
        (PMF.uniformOfFintype (Bits rootWidth)).map (fun q => (tree,p,q)) := by
  simp only [sender,law_pair,law_bits,law_tree,PMF.map_bind,PMF.map_comp,Function.comp_def]
/-- The bit tape can only generate its declared public shape. -/
def shapeOf : TwoPhaseTape → Shape
  | .source id _ p q => .source id p.spec q.spec
  | .parent id p q ar ch => .parent id p.spec q.spec ar (fun i => shapeOf (ch i))

theorem vec_all {X : Type} {n : ℕ} (a : Fin n → Reader X) (predicate : Fin n → X → Prop)
    (ok : ∀ i t, predicate i ((a i).read t)) :
    ∀ t i, predicate i ((vec n a).read t i) := by
  induction n with
  | zero => intro _ i; exact Fin.elim0 i
  | succ n ih =>
    intro t i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ok 0 _
    · exact ih (Fin.tail a) (Fin.tail predicate) (fun j => ok j.succ) _ j

theorem tree_shape {n : ℕ} (code : Bits n → Message) (s : Shape) :
    ∀ t, shapeOf ((tree code s).read t) = s := by
  induction s with
  | source id p q => intro t; rfl
  | parent id p q ar ch ih =>
    intro t
    apply congrArg (Shape.parent id p q ar)
    funext i
    exact vec_all (fun j => tree code (ch j)) (fun j x => shapeOf x = ch j) ih _ i

abbrev Jobs := List (ℕ × NodeSpec)

def publicJobs (js : List Job) : Jobs := js.map fun j => (j.id,j.spec)

def firstSources : Shape → Jobs
  | .source id p _ => [(id,p)]
  | .parent _ _ _ _ ch => (List.ofFn fun i => firstSources (ch i)).flatten

def firstParents : Shape → Jobs
  | .source .. => []
  | .parent id p _ _ ch => (List.ofFn fun i => firstParents (ch i)).flatten ++ [(id,p)]

def secondOrder : Shape → Jobs
  | .source id _ q => [(id,q)]
  | .parent id _ q _ ch => (List.ofFn fun i => secondOrder (ch i)).flatten ++ [(id,q)]

private theorem metadata_flat {n : ℕ} (f : Fin n → List Job) :
    publicJobs (List.ofFn f).flatten = (List.ofFn fun i => publicJobs (f i)).flatten := by
  simp [publicJobs,List.map_flatten,List.map_ofFn,Function.comp_def]

theorem firstMetadata (im : Message → Message) (t : TwoPhaseTape) :
    publicJobs (t.firstTree im).sources = firstSources (shapeOf t) ∧
      publicJobs (t.firstTree im).parents = firstParents (shapeOf t) := by
  induction t with
  | source => exact ⟨rfl,rfl⟩
  | parent id p q ar ch ih =>
    constructor
    · simp only [TwoPhaseTape.firstTree,Tree.join,Tree.sources,shapeOf,firstSources,metadata_flat]
      exact congrArg (fun f : Fin ar → Jobs => (List.ofFn f).flatten) (funext fun j => (ih j).1)
    · change publicJobs (_ ++ [_]) = _ ++ [_]
      rw [show ∀ l m, publicJobs (l ++ m) = publicJobs l ++ publicJobs m from fun l m => List.map_append ..,metadata_flat]
      exact congrArg (fun f : Fin ar → Jobs => (List.ofFn f).flatten ++ [(id,p.spec)])
        (funext fun j => (ih j).2)

theorem secondMetadata (t : TwoPhaseTape) :
    publicJobs t.secondTree.postorder = secondOrder (shapeOf t) := by
  induction t with
  | source => rfl
  | parent id p q ar ch ih =>
    change publicJobs (_ ++ [_]) = _ ++ [_]
    rw [show ∀ l m, publicJobs (l ++ m) = publicJobs l ++ publicJobs m from fun l m => List.map_append ..,metadata_flat]
    exact congrArg (fun f : Fin ar → Jobs => (List.ofFn f).flatten ++ [(id,q.spec)]) (funext ih)

def zeroRows : (m k : ℕ) → Rows m k
  | 0, _ => ()
  | m+1, k => (fun _ => false,zeroRows m k)

def insertRows (id : ℕ) (N : NodeSpec) (rows : Rows N.challenges N.outputWidth)
    (tail : RowTape) : RowTape := fun j M =>
  if h : j = id ∧ N.challenges = M.challenges ∧ N.outputWidth = M.outputWidth then
    cast (congrArg₂ Rows h.2.1 h.2.2) rows
  else tail j M

theorem insertedRows (id : ℕ) (N : NodeSpec) (rows : Rows N.challenges N.outputWidth) (tail : RowTape) :
    insertRows id N rows tail id N = rows := by simp [insertRows]

def table : Jobs → Reader RowTape
  | [] => pure (fun _ N => zeroRows N.challenges N.outputWidth)
  | (id,N)::jobs => ((rowTape N.challenges N.outputWidth).pair (table jobs)).map
      (fun r => insertRows id N r.1 r.2)

noncomputable def tableLaw : Jobs → PMF RowTape
  | [] => PMF.pure (fun _ N => zeroRows N.challenges N.outputWidth)
  | (id,N)::jobs => (NativeIHSource.uniformRows N.outputWidth N.challenges).bind fun rows =>
      (tableLaw jobs).map (insertRows id N rows)

theorem table_law (jobs : Jobs) : (table jobs).law = tableLaw jobs := by
  induction jobs with
  | nil => exact law_pure _
  | cons key rest ih =>
    rcases key with ⟨id,N⟩
    simp only [table,tableLaw,law_map,law_pair,rowTape_law,ih,PMF.map_bind,PMF.map_comp,Function.comp_def]

def repliesTo (rows : RowTape) (jobs : Jobs) : List Message :=
  jobs.flatMap fun (id,N) => rowReplies 0 (rows id N)

theorem replies_public (rows : RowTape) (jobs : List Job) : replies rows jobs = repliesTo rows (publicJobs jobs) :=
  by simp [replies,repliesTo,publicJobs,List.flatMap_map]

def receiver (s : Shape) := (table (firstSources s ++ firstParents s)).pair (table (secondOrder s))

/-- A fixed-width sender tape and an independent receiver tape. The two
fallback strings occupy their own blocks and are independent of both
native phases. Scheduled row keys are determined by the public shape. -/
def program {n : ℕ} (code : Bits n → Message) (s : Shape) (input : ℕ) :
    Program input (sender code s (input+1)).width (receiver s).width where
  tape t := ((sender code s (input+1)).read t).1
  padFirst t := ((sender code s (input+1)).read t).2.1
  padSecond t := ((sender code s (input+1)).read t).2.2
  rowsFirst t := ((receiver s).read t).1
  rowsSecond t := ((receiver s).read t).2
  repliesFirst t := repliesTo (((receiver s).read t).1) (firstSources s ++ firstParents s)
  repliesSecond t := repliesTo (((receiver s).read t).2) (secondOrder s)

theorem program_replies {n : ℕ} (code : Bits n → Message) (s : Shape) (width : ℕ)
    (H : HonestOpening.Primitives) (a : Bits (sender code s (width+1)).width) (r : Bits (receiver s).width) :
    let P := program code s width
    replies (P.rowsFirst r) (P.firstJobs H a) = P.repliesFirst r ∧
      replies (P.rowsSecond r) (P.secondJobs a) = P.repliesSecond r := by
  dsimp only
  let P := program code s width
  have treeShape : shapeOf (P.tape a) = s := tree_shape code s _
  obtain ⟨first,parents⟩ := firstMetadata H.image (P.tape a)
  have second := secondMetadata (P.tape a)
  rw [treeShape] at first parents second
  constructor
  · rw [replies_public]
    change repliesTo _ (publicJobs (_ ++ _)) = _
    rw [show ∀ l m, publicJobs (l ++ m) = publicJobs l ++ publicJobs m from fun l m => List.map_append ..,first,parents]
    rfl
  · rw [replies_public]
    exact congrArg (repliesTo (P.rowsSecond r)) second

theorem receiver_law (s : Shape) :
    (receiver s).law = (tableLaw (firstSources s ++ firstParents s)).bind fun first =>
      (tableLaw (secondOrder s)).map (first,·) := by
  simp only [receiver,law_pair,table_law]

end Reader
end OwfCommit.NativeTape
