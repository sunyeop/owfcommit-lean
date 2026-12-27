import OwfCommit.Trees.NativeTreeAuthenticity
import OwfCommit.Binding.NativeTape

/-!
# Public layout of the two commitment trees

Erasing private inputs and seeds preserves job dependencies, execution order and width
checks. With fixed input widths, the public tree shape suffices to check the layout of both
phases for all sender tapes.
-/
namespace OwfCommit.NativeTreeProtocol
open NativeHonestTree NativeTape InteractiveHashing HonestOpening
open scoped Classical
noncomputable section

private theorem encoded_length {m k : ℕ} (position : ℕ) (t : PublicTranscript m k) :
    (encodeFrom position t).length = m := by
  induction m generalizing position with
  | zero => rfl
  | succ m ih =>
    rcases t with ⟨⟨row,b⟩,rest⟩
    exact congrArg Nat.succ (ih (position+1) rest)

private def nodeHashAt (width s u : ℕ) (seed input : Message) : Message :=
  match decodeBits s seed, decodeBits u input with
  | some g, some x => List.ofFn (NativeIHSource.matrixHash g x : Bits width)
  | _, _ => []

def nodeHash (width : ℕ) (seed input : Message) : Message :=
  nodeHashAt width seed.length input.length seed input

def lookup (t : Transcript) (index : Message) : Message :=
  (wireLookup t.length index.length t index).getD []

/-- The two local primitives used by each accepted tree node are specified
on their serialized wires. The externally keyed target hash is separate. -/
def primitives (image : Message → Message) (target : Message → Message → Message)
    (mask : Message → Message → Bool) : Primitives where
  image := image
  nodeHash := nodeHash
  ihLabel := lookup
  targetHash := target
  bitHash := mask

theorem nodePrimitives (image : Message → Message) (target : Message → Message → Message)
    (mask : Message → Message → Bool) : NodePrimitives (primitives image target mask) where
  lookup N t d := by simp [primitives,lookup,encoded_length]
  hash N g x := by
    change nodeHashAt N.hashWidth (List.ofFn g).length (List.ofFn x).length (List.ofFn g) (List.ofFn x) = _
    rw [List.length_ofFn,List.length_ofFn]
    simp only [nodeHashAt,decodeBits_ofFn]

def clock (jobs : Reader.Jobs) : ℕ := (jobs.map fun k => k.2.rounds).sum

theorem clock_jobs (jobs : List Job) : rounds jobs = clock (Reader.publicJobs jobs) := by
  simp [rounds,clock,Reader.publicJobs,List.map_map,Function.comp_def]

def rootSpec : Shape → NodeSpec × NodeSpec
  | .source _ p q | .parent _ p q _ _ => (p,q)

theorem root_of_tape (image : Message → Message) (t : TwoPhaseTape) :
    ((t.firstTree image).rootJob.spec,t.secondTree.rootJob.spec) = rootSpec (Reader.shapeOf t) := by
  cases t <;> rfl

/-- Only node input widths, the ordering of their referenced children,
and the root output width remain to check for a concrete public schedule.
Both phase clocks and every actual receiver reply follow from that shape. -/
theorem layout {n width : ℕ} (code : Bits n → Message) (s : Shape) (H : Primitives)
    (first : ∀ t, wellFormed [] ((Reader.program code s width).firstJobs H t))
    (second : ∀ t, wellFormed [] ((Reader.program code s width).secondJobs t))
    (roots : (rootSpec s).1.outputWidth = width+1 ∧ (rootSpec s).2.outputWidth = width+1) :
    (Reader.program code s width).Layout H
      (clock (Reader.firstSources s ++ Reader.firstParents s)) (clock (Reader.secondOrder s)) where
  firstJobs := first
  secondJobs := second
  firstClock t := by
    let P := Reader.program code s width
    have shape : Reader.shapeOf (P.tape t) = s := Reader.tree_shape code s _
    obtain ⟨src,parents⟩ := Reader.firstMetadata H.image (P.tape t)
    rw [shape] at src parents
    rw [clock_jobs]
    change clock (Reader.publicJobs (_ ++ _)) = _
    exact congrArg clock ((List.map_append ..).trans (congrArg₂ List.append src parents))
  secondClock t := by
    let P := Reader.program code s width
    have shape : Reader.shapeOf (P.tape t) = s := Reader.tree_shape code s _
    rw [clock_jobs]
    exact congrArg clock ((Reader.secondMetadata (P.tape t)).trans (congrArg Reader.secondOrder shape))
  firstRowTape t r := (Reader.program_replies code s width H t r).1
  secondRowTape t r := (Reader.program_replies code s width H t r).2
  firstRoot t := by
    let P := Reader.program code s width
    have shape : Reader.shapeOf (P.tape t) = s := Reader.tree_shape code s _
    have eq := root_of_tape H.image (P.tape t)
    rw [shape] at eq
    exact (congrArg (fun v : NodeSpec × NodeSpec => v.1.outputWidth) eq).trans roots.1
  secondRoot t := by
    let P := Reader.program code s width
    have shape : Reader.shapeOf (P.tape t) = s := Reader.tree_shape code s _
    have eq := root_of_tape H.image (P.tape t)
    rw [shape] at eq
    exact (congrArg (fun v : NodeSpec × NodeSpec => v.2.outputWidth) eq).trans roots.2

/-- Erase secret words and seeds while keeping the exact dependency graph. -/
def eraseJob (j : Job) : Job :=
  { j with seed := fun _ => false, input := match j.input with
    | .source w => .source (List.replicate w.length false)
    | .children ids => .children ids }

def erase : NativeHonestTree.Tree → NativeHonestTree.Tree
  | .leaf j => .leaf (eraseJob j)
  | .parent j ar kids => .parent (eraseJob j) ar (fun i => erase (kids i))

theorem erase_id (t : NativeHonestTree.Tree) : (erase t).id = t.id := by cases t <;> rfl

theorem erase_join (id : ℕ) (N : NodeSpec) (seed : Bits N.seedWidth) (ar : ℕ)
    (kids : Fin ar → NativeHonestTree.Tree) :
    erase (NativeHonestTree.Tree.join id N seed ar kids) =
      NativeHonestTree.Tree.join id N (fun _ => false) ar (fun i => erase (kids i)) := by
  simp [NativeHonestTree.Tree.join,erase,eraseJob,Job.parent,erase_id]

def shapeTree (phase : Bool) (sourceWidth : ℕ) : Shape → NativeHonestTree.Tree
  | .source id p q =>
    .leaf ⟨id, if phase then q else p, .source (List.replicate sourceWidth false),fun _ => false⟩
  | .parent id p q ar kids =>
    NativeHonestTree.Tree.join id (if phase then q else p) (fun _ => false) ar
      (fun i => shapeTree phase sourceWidth (kids i))

theorem erased_phases {n firstWidth secondWidth : ℕ} (code : Bits n → Message) (H : Primitives)
    (first : ∀ x, (H.image (code x)).length = firstWidth) (second : ∀ x, (code x).length = secondWidth)
    (s : Shape) : ∀ t, let run := (Reader.tree code s).read t
      erase (run.firstTree H.image) = shapeTree false firstWidth s ∧
      erase run.secondTree = shapeTree true secondWidth s := by
  induction s with
  | source id p q =>
    intro t
    let sample : Bits n := (TwoPhaseCommitment.splitTape _ _ t).1
    constructor
    · exact congrArg (fun len => NativeHonestTree.Tree.leaf ⟨id,p,.source (List.replicate len false),fun _ => false⟩)
        (first sample)
    · exact congrArg (fun len => NativeHonestTree.Tree.leaf ⟨id,q,.source (List.replicate len false),fun _ => false⟩)
        (second sample)
  | parent id p q ar kids ih =>
    intro t
    let draw := Reader.vec ar (fun i => Reader.tree code (kids i))
    let kid := draw.read ((TwoPhaseCommitment.splitTape _ _ t).1)
    have ok (i : Fin ar) := Reader.vec_all (fun j => Reader.tree code (kids j))
      (fun j r => erase (r.firstTree H.image) = shapeTree false firstWidth (kids j) ∧
        erase r.secondTree = shapeTree true secondWidth (kids j)) ih ((TwoPhaseCommitment.splitTape _ _ t).1) i
    constructor
    · change erase (NativeHonestTree.Tree.join id p _ ar (fun i => (kid i).firstTree H.image)) = _
      exact (erase_join ..).trans (congrArg (NativeHonestTree.Tree.join id p (fun _ => false) ar)
        (funext fun i => (ok i).1))
    · change erase (NativeHonestTree.Tree.join id q _ ar (fun i => (kid i).secondTree)) = _
      exact (erase_join ..).trans (congrArg (NativeHonestTree.Tree.join id q (fun _ => false) ar)
        (funext fun i => (ok i).2))

private theorem erase_map {a : ℕ} (f : Fin a → List Job) :
    (List.ofFn f).flatten.map eraseJob = (List.ofFn fun i => (f i).map eraseJob).flatten := by
  simp [List.map_flatten,List.map_ofFn,Function.comp_def]

theorem erase_orders (t : NativeHonestTree.Tree) :
    t.sources.map eraseJob = (erase t).sources ∧ t.parents.map eraseJob = (erase t).parents ∧
      t.postorder.map eraseJob = (erase t).postorder := by
  induction t with
  | leaf j => exact ⟨rfl,rfl,rfl⟩
  | parent j ar ch ih =>
    simp only [NativeHonestTree.Tree.sources,NativeHonestTree.Tree.parents,NativeHonestTree.Tree.postorder,
      erase,List.map_append,List.map_cons,List.map_nil,erase_map,(fun i => (ih i).1),
      (fun i => (ih i).2.1),(fun i => (ih i).2.2),and_self]

theorem wellFormed_erase (log : WidthLog) (jobs : List Job) :
    wellFormed log (jobs.map eraseJob) ↔ wellFormed log jobs := by
  induction jobs generalizing log with
  | nil => rfl
  | cons j jobs ih =>
    have w : (eraseJob j).input.width log = j.input.width log := by
      cases hj : j.input <;> simp [eraseJob,hj,Input.width]
    simp only [List.map_cons,wellFormed,w,ih]
    rfl

/-- This public layout check is independent of the sender's tape. -/
theorem publicLayout {n width u v : ℕ} (code : Bits n → Message) (s : Shape) (H : Primitives)
    (fw : ∀ x, (H.image (code x)).length = u) (sw : ∀ x, (code x).length = v)
    (first : wellFormed [] (shapeTree false u s).firstOrder) (second : wellFormed [] (shapeTree true v s).postorder)
    (roots : (rootSpec s).1.outputWidth = width+1 ∧ (rootSpec s).2.outputWidth = width+1) :
    (Reader.program code s width).Layout H
      (clock (Reader.firstSources s ++ Reader.firstParents s)) (clock (Reader.secondOrder s)) := by
  apply layout code s H _ _ roots
  · intro t
    apply (wellFormed_erase ..).mp
    let a := ((Reader.program code s width).tape t).firstTree H.image
    obtain ⟨src,parents,_⟩ := erase_orders a
    change wellFormed [] ((a.sources ++ a.parents).map eraseJob)
    rw [List.map_append,src,parents]
    have same : erase a = shapeTree false u s := (erased_phases code H fw sw s _).1
    rw [same]
    exact first
  · intro t
    apply (wellFormed_erase ..).mp
    let a := ((Reader.program code s width).tape t).secondTree
    change wellFormed [] (a.postorder.map eraseJob)
    rw [(erase_orders a).2.2]
    have same : erase a = shapeTree true v s := (erased_phases code H fw sw s _).2
    rw [same]
    exact second

private theorem shape_eq (t : TwoPhaseTape) : t.publicShape = Reader.shapeOf t := by
  induction t with
  | source => rfl
  | parent id p q ar ch ih => exact congrArg (Shape.parent id p.spec q.spec ar) (funext ih)

def checkedCode {n width u v : ℕ} (code : Bits n → Message) (s : Shape)
    (image : Message → Message) (target : Message → Message → Message) (mask : Message → Message → Bool)
    (fw : ∀ x, (image (code x)).length = u) (sw : ∀ x, (code x).length = v)
    (first : wellFormed [] (shapeTree false u s).firstOrder) (second : wellFormed [] (shapeTree true v s).postorder)
    (roots : (rootSpec s).1.outputWidth = width+1 ∧ (rootSpec s).2.outputWidth = width+1) :
    TwoPhaseCommitment.TreeCode (primitives image target mask) width
      (clock (Reader.firstSources s ++ Reader.firstParents s)) (clock (Reader.secondOrder s))
      (Reader.sender code s (width+1)).width (Reader.receiver s).width :=
  (Reader.program code s width).checkedTreeCode s (nodePrimitives image target mask)
    (publicLayout code s _ fw sw first second roots)
    (fun _ => (shape_eq _).trans (Reader.tree_shape code s _))

end
end OwfCommit.NativeTreeProtocol
