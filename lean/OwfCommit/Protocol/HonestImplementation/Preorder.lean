import OwfCommit.Protocol.HonestImplementation.TapeRead

/-! Recover each pre-order entry by its unique public identifier. -/
namespace OwfCommit.HonestImplementationPreorder

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open FairTapeMachine (WidthCode WidthProgram)
open GateArithmeticTable (room lift index source extended)
open WordAlgorithmSum (logTwo numEq testLt modulo)
open GateArithmeticPacket (cat)
open TwoPhaseCommitment InteractiveHashing HonestOpening
open HonestImplementationBits
open WordAlgorithmVector (eqWord)
open WordAlgorithmPredicate
open IndexedHashCircuitValid (sized of_sized)
open GraphWire (readUnary takeExact parseFrame frame)
open WordAlgorithmEqual (words)
open WordAlgorithmFrame
open WordAlgorithmScan (skip past scan wrap field)
open GraphWire (encodeVector parseVector)
open WordAlgorithmFields
open WordAlgorithmTrace (record body item)
open WordAlgorithmHistory (History sizeOfTrace content make headPart tailPart singleton concat)
open WordAlgorithmArray (front)
open WordAlgorithmGather (same every histories)
open HonestImplementationPrefix (entryAt)
open HonestImplementationExecute (Engine provided adapt)
open HonestImplementationPrimitives (Ops)
open WordAlgorithmSequence (Data serial chunk total)
open WordAlgorithmGather (gather)
open HonestImplementationCases (Bit Some byTest casesOf defaultCase flag yes no)
open WordAlgorithmList (collect prefixPart concatenate)
open WordAlgorithmScan (project)
open WordAlgorithmFind (tag Found present recover search)
open HonestImplementationNode (Node makeNode)
open NativeHonestTree (Job Done NodeSpec Progress PhaseResult)
open HonestImplementationSpec (Spec)
open HonestImplementationRules (challenges)
open NativeHonestTree (Input)
open HonestImplementationJob (task arg done spec Task unpack)
open HonestImplementationCompress (compress)
open HonestImplementationProgress (report)
open WordAlgorithmMapM (tag_drop)
open NativeHonestTree (Shape TwoPhaseTape NodeTape subtreeSize)
open NativeTape (Reader)
open WordAlgorithmSequence (cost total serial_size total_append)
open HonestImplementationJob (specCode readSpec)
open HonestImplementationTraverse (Traversal)
open HonestImplementationSplit (left_eq right_eq prefix_eq)
open HonestImplementationSpec (pick row)
open WordAlgorithmGather (measure)
open HonestImplementationTiles (Tile top list place shift rangeIds rootTile)
open WordAlgorithmData (many vector)
open HonestImplementationSweep (level)
open HonestImplementationTileCode (code placeCode)
open WordAlgorithmSequence (total_cons total_ofFn)
open HonestImplementationCompute (bound7)
open NativeTape.Reader (shapeOf)
open HonestImplementationTiles (place_map gather_map)
open WordAlgorithmSegments (span span_append segments segments_append)
open WordAlgorithmSequence (chunk_append chunk_cons)
open ThresholdParameters (inputWidth pad)
open HonestImplementationAtoms (Atom flatten leaf encode)
open IndexedHashCircuitValid (parts)
open HonestImplementationTapeRead (Post)
open HonestImplementationTileGrid (Layouts)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem locate (T : TwoPhaseTape) (h : (shapeOf T).ids.Nodup)
    {a : Atom} (ha : a ∈ flatten false T) :
    (flatten true T).find? (fun v => v.tile.id == a.tile.id) = some a := by
  have P := HonestImplementationAtoms.perm T
  rw [← HonestImplementationAtoms.identifiers] at h
  cases e : (flatten true T).find? (fun v => v.tile.id == a.tile.id) with
  | none => exact False.elim (List.find?_eq_none.mp e a (P.mem_iff.mp ha) (by simp))
  | some b =>
    have same := List.find?_some e
    exact congrArg some (List.inj_on_of_nodup_map h
      (P.mem_iff.mpr (List.mem_of_find?_eq_some e)) ha (eq_of_beq same))

variable {X : Type} {r n : X → ℕ} {u : X → Word} {T : X → TwoPhaseTape} {a : X → Atom}

structure Parts (r : X → ℕ) (u : X → Word) (a : X → Atom) : Prop where
  tile : HonestImplementationTileCode.Fields r u (fun x => (a x).tile)
  preimage : Computes r u (fun x => (a x).preimage)
  first : Computes r u (fun x => List.ofFn (a x).first)
  second : Computes r u (fun x => List.ofFn (a x).second)

theorem parts (input : Fits r u) (A : Computes r u (fun x => encode (a x))) :
    Parts r u a := by
  unfold encode at A
  obtain ⟨P,A⟩ := project input A
  obtain ⟨X0,A⟩ := project input A
  obtain ⟨Q,A⟩ := project input A
  exact ⟨HonestImplementationTileCode.read (v := fun x => (a x).tile) input P,X0,Q,A⟩

theorem find (input : Fits r u) (L : Post r u T) (N : Computes r u (digits n)) :
    Found r u (fun _ => encode) (fun x =>
      (flatten true (T x)).find? (fun v => v.tile.id == n x)) := by
  apply search (f := fun x v => v.tile.id == n x) input L
  intro Y p w z h U Z
  have B := (parts (a := z) h Z).tile.root
  apply (natEq h B (U.seq (N.restrict p))).output
  exact fun _ => congrArg (fun t => [t]) (Bool.eq_iff_iff.mpr (by simp))

abbrev Pre (r : X → ℕ) (u : X → Word) (T : X → TwoPhaseTape) :=
  Data r u (fun _ => encode) (fun x => flatten false (T x))

theorem order (input : Fits r u) (L : Post r u T)
    (D : Layouts r u (fun x => shapeOf (T x))) (ok : ∀ x, (shapeOf (T x)).ids.Nodup) :
    Pre r u T := by
  let e := fun a : Atom => code a.tile
  have C : Data r u (fun _ => e) (fun x => flatten false (T x)) := by
    apply (D false).output
    intro x
    dsimp only
    rw [← HonestImplementationAtoms.tiles]
    simp only [serial,List.length_map,chunk,List.flatMap_map,e]
  refine WordAlgorithmPair.mk input (WordAlgorithmSequence.count input C) ?_
  apply collect (g := fun _ a => frame (encode a)) input C
  intro Y p w i h U _ Z
  let z := fun y => (flatten false (T (p y))).get (i y)
  have J := (HonestImplementationTileCode.read (v := fun y => (z y).tile) h Z).root
  have A := find (T := fun y => T (p y)) h (U.seq (L.restrict p)) J
  exact wrap h (recover (a := z) h A (fun y => locate _ (ok (p y)) (List.get_mem ..)))

end OwfCommit.HonestImplementationPreorder
