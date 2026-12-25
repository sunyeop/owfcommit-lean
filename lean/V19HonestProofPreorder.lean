import V19HonestProofTapeRead

/-! Recover each pre-order entry by its unique public identifier. -/
namespace OwfCommit.V19HonestProofPreorder

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FairTapeMachine (WidthCode WidthProgram)
open V19CircuitProofTable (room lift index source extended)
open V19RoutineProofSum (logTwo numEq testLt modulo)
open V19CircuitProofPacket (cat)
open TwoPhaseCommitment InteractiveHashing HonestOpening
open V19HonestProofBits
open V19RoutineProofVector (eqWord)
open V19RoutineProofPredicate
open V19HashProofValid (sized of_sized)
open GraphWire (readUnary takeExact parseFrame frame)
open V19RoutineProofEqual (words)
open V19RoutineProofFrame
open V19RoutineProofScan (skip past scan wrap field)
open GraphWire (encodeVector parseVector)
open V19RoutineProofFields
open V19RoutineProofTrace (record body item)
open V19RoutineProofHistory (History sizeOfTrace content make headPart tailPart singleton concat)
open V19RoutineProofArray (front)
open V19RoutineProofGather (same every histories)
open V19HonestProofPrefix (entryAt)
open V19HonestProofExecute (Engine provided adapt)
open V19HonestProofPrimitives (Ops)
open V19RoutineProofSequence (Data serial chunk total)
open V19RoutineProofGather (gather)
open V19HonestProofCases (Bit Some byTest casesOf defaultCase flag yes no)
open V19RoutineProofList (collect prefixPart concatenate)
open V19RoutineProofScan (project)
open V19RoutineProofFind (tag Found present recover search)
open V19HonestProofNode (Node makeNode)
open NativeHonestTree (Job Done NodeSpec Progress PhaseResult)
open V19HonestProofSpec (Spec)
open V19HonestProofRules (challenges)
open NativeHonestTree (Input)
open V19HonestProofJob (task arg done spec Task unpack)
open V19HonestProofCompress (compress)
open V19HonestProofProgress (report)
open V19RoutineProofMapM (tag_drop)
open NativeHonestTree (Shape TwoPhaseTape NodeTape subtreeSize)
open NativeTape (Reader)
open V19RoutineProofSequence (cost total serial_size total_append)
open V19HonestProofJob (specCode readSpec)
open V19HonestProofTraverse (Traversal)
open V19HonestProofSplit (left_eq right_eq prefix_eq)
open V19HonestProofSpec (pick row)
open V19RoutineProofGather (measure)
open V19HonestProofTiles (Tile top list place shift rangeIds rootTile)
open V19RoutineProofData (many vector)
open V19HonestProofSweep (level)
open V19HonestProofTileCode (code placeCode)
open V19RoutineProofSequence (total_cons total_ofFn)
open V19HonestProofCompute (bound7)
open NativeTape.Reader (shapeOf)
open V19HonestProofTiles (place_map gather_map)
open V19RoutineProofSegments (span span_append segments segments_append)
open V19RoutineProofSequence (chunk_append chunk_cons)
open V19Parameters (inputWidth pad)
open V19HonestProofAtoms (Atom flatten leaf encode)
open V19HashProofValid (parts)
open V19HonestProofTapeRead (Post)
open V19HonestProofTileGrid (Layouts)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem locate (T : TwoPhaseTape) (h : (shapeOf T).ids.Nodup)
    {a : Atom} (ha : a ∈ flatten false T) :
    (flatten true T).find? (fun v => v.tile.id == a.tile.id) = some a := by
  have P := V19HonestProofAtoms.perm T
  rw [← V19HonestProofAtoms.identifiers] at h
  cases e : (flatten true T).find? (fun v => v.tile.id == a.tile.id) with
  | none => exact False.elim (List.find?_eq_none.mp e a (P.mem_iff.mp ha) (by simp))
  | some b =>
    have same := List.find?_some e
    exact congrArg some (List.inj_on_of_nodup_map h
      (P.mem_iff.mpr (List.mem_of_find?_eq_some e)) ha (eq_of_beq same))

variable {X : Type} {r n : X → ℕ} {u : X → Word} {T : X → TwoPhaseTape} {a : X → Atom}

structure Parts (r : X → ℕ) (u : X → Word) (a : X → Atom) : Prop where
  tile : V19HonestProofTileCode.Fields r u (fun x => (a x).tile)
  preimage : Computes r u (fun x => (a x).preimage)
  first : Computes r u (fun x => List.ofFn (a x).first)
  second : Computes r u (fun x => List.ofFn (a x).second)

theorem parts (input : Fits r u) (A : Computes r u (fun x => encode (a x))) :
    Parts r u a := by
  unfold encode at A
  obtain ⟨P,A⟩ := project input A
  obtain ⟨X0,A⟩ := project input A
  obtain ⟨Q,A⟩ := project input A
  exact ⟨V19HonestProofTileCode.read (v := fun x => (a x).tile) input P,X0,Q,A⟩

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
    rw [← V19HonestProofAtoms.tiles]
    simp only [serial,List.length_map,chunk,List.flatMap_map,e]
  refine V19RoutineProofPair.mk input (V19RoutineProofSequence.count input C) ?_
  apply collect (g := fun _ a => frame (encode a)) input C
  intro Y p w i h U _ Z
  let z := fun y => (flatten false (T (p y))).get (i y)
  have J := (V19HonestProofTileCode.read (v := fun y => (z y).tile) h Z).root
  have A := find (T := fun y => T (p y)) h (U.seq (L.restrict p)) J
  exact wrap h (recover (a := z) h A (fun y => locate _ (ok (p y)) (List.get_mem ..)))

end OwfCommit.V19HonestProofPreorder
