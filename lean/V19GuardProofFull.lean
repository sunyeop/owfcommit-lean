import V19GuardProofPermutation
import V19NPLocalOpening

/-! Compare the full-response wire to a canonical encoding, and compute the verified permutation and witnesses on every input. -/
namespace OwfCommit.V19GuardProofFull

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofTable (room lift source extended)
open V19RoutineProofSum (numEq)
open V19CircuitProofPacket (cat)
open V19RoutineProofPredicate (Checks natEq natLt iteWord transfer)
open V19RoutineProofScan (skip scan wrap field prefixLen)
open V19RoutineProofTrace (record)
open V19RoutineProofSequence (Data)
open V19HonestProofCases (Bit byTest)
open V19HonestProofBits (both len neg)
open V19QueryProofBinary (count)
open V19QueryProofEdge (endpoints Permutation)
open HamiltonianProtocol MatrixGuess
open V19PublicKey V19IndexedWireHash
open V19FairTapeMachine (WidthCode)
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

open V19GuardProofBasic V19GuardProofPermutation
open V19GuardProofCycle (liftWord)
open GraphWire (encode checkWire decode encodeVertex)
open private OwfCommit.GraphWire.edgeVector from GraphWire
open private OwfCommit.V19NPLocalOpening.decodeFull from V19NPLocalOpening

local notation "decoded" => OwfCommit.V19NPLocalOpening.decodeFull

def isFull (h : ℕ) (m : Word) : Bool :=
  match decode h m with
  | some (.full _) => true
  | _ => false

theorem recognized {k : ℕ} {w : Word} (ok : isFull k w = true) :
    ∃ a : FullResponse k, w = encode (.full a) := by
  unfold isFull at ok
  cases h : decode k w with
  | none => rw [h] at ok; contradiction
  | some a =>
    cases a with
    | cycle => rw [h] at ok; contradiction
    | full a => exact ⟨a,GraphWire.decode_eq_some_iff.mp h⟩

theorem fallback {k : ℕ} {w : Word} (bad : isFull k w = false) :
    decoded k w = ⟨Equiv.refl _,fun _ => []⟩ := by
  unfold isFull at bad
  unfold OwfCommit.V19NPLocalOpening.decodeFull
  cases h : decode k w with
  | none => rfl
  | some a => cases a with
    | cycle => rfl
    | full => rw [h] at bad; contradiction

theorem valid_perm {k : ℕ} {w : Word} (g : Good k w) (ok : isFull k w = true) :
    (decoded k w).π = perm g := by
  obtain ⟨a,rfl⟩ := recognized ok
  rw [OwfCommit.V19NPLocalOpening.decodeFull,GraphWire.decode_encode]
  exact Equiv.ext (fun j => Fin.ext (image_encoded a j).symm)

theorem full_equation {k : ℕ} (P : BitProtocol) (n : ℕ) (G : Graph k) (t : Commitments k)
    (m : Word) :
    checkWire P n G t false m = (isFull k m && decide (∀ i : Fin (entries k),
      let e := (edgeOrder k).get i
      P.verify n (t e) (relabelGraph (decoded k m).π G e) ((decoded k m).witness e) = true)) := by
  unfold checkWire isFull OwfCommit.V19NPLocalOpening.decodeFull
  cases decode k m with
  | none => rfl
  | some a =>
    cases a with
    | cycle => rfl
    | full a =>
      rw [check,checkFull,Bool.true_and]
      exact decide_eq_decide.mpr (allEdges _).symm

variable {X : Type} {r h : X → ℕ} {u m : X → Word}
    {i : ∀ x, Fin (entries (h x))} {G : ∀ x, Graph (h x)}

theorem canonical (input : Fits r u) (H : Computes r u (digits h)) (M : Computes r u m)
    (g : ∀ x, Good (h x) (m x)) :
    Computes r u (fun x => encode (.full (candidate (g x)))) := by
  have D := room input H
  have K := lift input H H
  have A := image D K (liftWord input H M) (V19CircuitProofTable.index input H)
  have zeros := uniformBits D (minus D K (plus D A (number D 1))) false
  have vertex := V19RoutineProofPair.mk D A zeros
  have first := table (f := fun x i => encodeVertex (perm (g x) i)) input H vertex
  have E := count input H
  have F := room input E
  have Z := readWitness F (lift input E H) (liftWord input E M) (V19CircuitProofTable.index input E)
  have second := table (f := fun x i => GraphWire.frame (witnessAt (h x) (m x) i.val)) input E (wrap F Z)
  apply (cat input (literal input [false]) (cat input first second)).output
  intro x
  simp only [encode,V19QueryProofBinary.vector_eq,OwfCommit.GraphWire.edgeVector,candidate,pos_edge,
    List.cons_append,List.nil_append]

theorem parsed (input : Fits r u) (H : Computes r u (digits h)) (M : Computes r u m) :
    Bit r u (fun x => isFull (h x) (m x)) := by
  apply byTest input (good input H M)
  · intro Y p hz
    have g := fun y => of_decide_eq_true (hz y)
    have D := Poly.restrict input p
    have V := canonical D (H.restrict p) (M.restrict p) g
    apply (V19RoutineProofEqual.words D V (M.restrict p)).output
    intro y
    apply congrArg (fun z => [z])
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    constructor
    · intro eq
      have d := GraphWire.decode_eq_some_iff.mpr eq.symm
      simp only [isFull,d]
    · intro ok
      obtain ⟨a,eq⟩ := recognized ok
      exact (show ∀ (v : Word) (s : Good (h (p y)) v), v = encode (.full a) →
          encode (.full (candidate s)) = v from by
        rintro _ s rfl
        rw [candidate_encoded]) _ (g y) eq
  · intro Y p hz
    apply (literal (Poly.restrict input p) [false]).output
    intro y
    have bad := of_decide_eq_false (hz y)
    apply congrArg (fun z => [z])
    symm
    apply Bool.eq_false_iff.mpr
    intro ok
    obtain ⟨a,eq⟩ := recognized ok
    apply bad
    rw [eq]
    exact good_encoded a

theorem edge (input : Fits r u) (H : Computes r u (digits h))
    (V : Computes r u (fun x => List.ofFn (fun j => G x ((edgeOrder _).get j))))
    (M : Computes r u m) (J : Computes r u (digits fun x => (i x).val)) :
    Bit r u (fun x => relabelGraph (decoded (h x) (m x)).π (G x) ((edgeOrder _).get (i x))) ∧
    Computes r u (fun x => (decoded (h x) (m x)).witness ((edgeOrder _).get (i x))) := by
  have B := parsed input H M
  constructor
  · apply byTest input B
    · intro Y p ok
      have images (y : Y) : Good (h (p y)) (m (p y)) := by
        obtain ⟨a,eq⟩ := recognized (ok y)
        rw [eq]
        exact good_encoded a
      have same (y : Y) : (decoded (h (p y)) (m (p y))).π = perm (images y) :=
        valid_perm (images y) (ok y)
      have D := Poly.restrict input p
      have K := H.restrict p
      let e := fun y => (edgeOrder _).get (i (p y))
      have Z := tableOfPerm D K (M.restrict p) images
      obtain ⟨A,Q⟩ := endpoints (i := fun y => i (p y)) D K (J.restrict p)
      obtain ⟨L,R⟩ := V19QueryProofGraph.relabeled (e := e) (σ := fun y => perm (images y)) D K Z A Q
      apply (graphRead (G := fun y => G (p y)) (e := fun y => (Edge.perm (perm (images y))).symm (e y))
        D K (V.restrict p) L R).output
      intro y
      simp only [relabelGraph,same,e]
    · intro Y p bad
      apply (readBit (v := fun x j => G x ((edgeOrder _).get j)) (i := i) input V J).restrict p |>.output
      intro y
      simp only [fallback (bad y),relabelGraph]
      have id : Edge.perm (Equiv.refl (Fin (h (p y)))) = Equiv.refl _ :=
        Equiv.ext (fun e => Edge.between_endpoints e)
      rw [id]
      rfl
  · have A := readWitness input H M J
    apply (byBit input B A (literal input [])).output
    intro x
    cases hB : isFull (h x) (m x) with
    | false => rw [fallback hB]; rfl
    | true =>
      obtain ⟨a,eq⟩ := recognized hB
      rw [eq,OwfCommit.V19NPLocalOpening.decodeFull,GraphWire.decode_encode]
      simpa only [pos_edge,ite_true] using witness_encoded a ((edgeOrder _).get (i x))

end OwfCommit.V19GuardProofFull
