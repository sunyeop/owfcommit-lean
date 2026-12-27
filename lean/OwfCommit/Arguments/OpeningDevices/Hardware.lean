import OwfCommit.Recording.Controller.Program
import OwfCommit.Arguments.OpeningDevices.Controller
import OwfCommit.Arguments.OpeningDevices.Request

/-! Realize the entire table using common widths for all slots and
queries.  The width budget is selected before any slot runs. -/
namespace OwfCommit.OpeningDevice

open ClassicalInteraction RepairOperation TrialSubspace
open TrialSubspace.Bank (Factors up label active slotRepair)
open TrialWireValid (start live size)
open TrialWireNested (Tag both)
open TrialWireLayout (Recorded wires)
open TrialWireCompare (cost)
open TrialWireFinish (CoarseBits AcceptBit block coarseExact)
open TrialWireReport (state)
open TrialWireFinalController (Pair Terminal program)
open RecorderControllerKit (Kit)
open TrialSubspace.Emit (cellCode cellDecode cell_inverse Decoder)
open SourceStopExecution.Recorder (Record)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false


open AdaptiveTrialData (Device Built Tagged)
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmMul WordAlgorithmBit
open WordAlgorithmRelease WordAlgorithmGrowth WordAlgorithmLoop
open WordAlgorithmTable (Given)
open WordAlgorithmSum (numEq)
open GateArithmeticTable (index lift room)
open ResponseSamplerData (Access Serves)
open GateArithmeticPacket (cat)
open VerifierInputList (Commands)
open GateStream (rawStep encodeStep)
open MeasuredProgramSpec (record)


open RecorderControllerProgram (Devices Generates Allocation)
open ResponseSamplerLabel (width)
open FiniteGateSet (basis)
open ProtectedMiss (indicesAt)

variable {X : Type} {r p n b T m d L j g k fuel w : X → ℕ} {u : X → Word}

abbrev estimates (w : ℕ) := 2*(w+1)+1
abbrev durationOf (w : ℕ) := 12*(w+1)+7
abbrev count (w : X → ℕ) := fun x => estimates (w x)
abbrev capacity (n b : X → ℕ) := fun x => fieldsWidth (width (n x) (b x)) (n x)
abbrev Hardware (p n b L w m d : X → ℕ) :=
  Devices p (capacity n b) (Query.x (L:=L))
    (Slot.query (L:=L) (e:=count w) (m:=m) (d:=d))

structure Shape (p n b T m d j g k : X → ℕ) where
  position : X → ℕ
  pos : ∀ x, 2^position x = T x
  slot : X → ℕ
  slots : ∀ x, 2^slot x = m x
  room : ∀ x, widthAll (p x) (j x) (g x) ≤ k x
  seed : ∀ x, d x ≤ k x
  stop : ∀ x, position x ≤ k x
  tape : ∀ x, T x*slot x ≤ k x

variable {B : Hardware p n b L w m d} (h : Allocation B j g k)
    (S : Shape p n b T m d j g k)
    (target : ∀ x, Fin (indicesAt (n x)) → Bool)

def place (z : Slot L (count w) m d) :
    Placement (p z.query.x) (j z.query.x) (g z.query.x)
      (width (n z.query.x) (b z.query.x)) (n z.query.x) (k z.query.x) where
  D := B.trial z
  E := B.test z
  left := (h.enough z).left
  right := (h.enough z).right
  costJ := (h.enough z).trial
  costE := (h.enough z).estimate
  freeJ := h.left z.query.x
  freeE := h.right z.query.x
  time := by
    have t := (h.enough z).compare
    refine le_trans ?_ t
    unfold capacity fieldsWidth TrialWireCompare.cost
    gcongr <;> omega

def table (fuel : X → ℕ) (y : Query L) :
    Table (p y.x) (j y.x) (g y.x) (k y.x) (T y.x) (m y.x)
      (count w y.x) (d y.x) (n y.x) (b y.x) (durationOf (w y.x)) (fuel y.x) where
  positionBits := S.position y.x
  positionEq := S.pos y.x
  slotBits := S.slot y.x
  slotEq := S.slots y.x
  estimate := (h.space y).run (w y.x)
  entry a l t := place h ⟨y,a,l,t⟩
  score := ⟨0,Nat.zero_lt_succ _⟩
  first := ⟨0,(S.slots y.x) ▸ (pow_pos (by decide) _)⟩
  target := target y.x
  room := S.room y.x
  seed := S.seed y.x
  stop := S.stop y.x
  tape := S.tape y.x

theorem getBuilt {Y Z : Type} {s : Y → ℕ} {v : Y → Word} {q p : Y → ℕ}
    {m : Z → ℕ} {a : Z → Word} {f : Z → Y} {D : ∀ y, Device (p y) (q y)}
    (A : Built s v D) (U : Access s v m a f) (N : Num s v q) :
    Built m a (fun z => D (f z)) := by
  refine ⟨U.get A.offset,U.get A.width,U.get A.commands,?_⟩
  have idx := index U.fit (U.get N)
  have plusBase := plus (room U.fit (U.get N))
    (lift U.fit (U.get N) (U.get A.offset)) idx
  exact numEq plusBase (fun z => ((D (f z.1)).span z.2).symm)

structure Digits (r : X → ℕ) (u : X → Word) (S : Shape p n b T m d j g k)
    (fuel w : X → ℕ) : Prop where
  bits : Num r u n
  left : Num r u j
  right : Num r u g
  limit : Num r u k
  count : Num r u T
  padded : Num r u m
  stop : Num r u S.position
  slot : Num r u S.slot
  seed : Num r u d
  pairs : Num r u w
  fuel : Num r u fuel
  width : Num r u (fun x => width (n x) (b x))

variable {v : Query L → Word} {z : Slot L (count w) m d → Word}

theorem inputs (O : Local r v z) (G : Generates B r u v z) (D : Digits r u S fuel w) :
    Inputs (scale r) v (fun y => table h S target fuel y) := by
  have A := G.query
  have H := A.fit
  have W := A.get D.pairs
  have clock := plus H (times H (number H 12) (plus H W (number H 1))) (number H 7)
  refine ⟨H,A.get D.bits,A.get G.memory,A.get D.left,A.get D.right,A.get D.limit,
    A.get D.count,A.get D.padded,A.get D.stop,A.get D.slot,A.get D.seed,clock,
    A.get D.fuel,A.get D.width,number H 0,number H 0,?_,?_⟩
  · exact RecorderControllerProgram.serves G h D.left D.right D.limit D.pairs
  intro Y s a f y c g F Y' C Z
  let l := fun i => (⟨f i,y i,c i,g i⟩ : Slot L (count w) m d)
  have L' := O.access l F Y' C Z
  exact ⟨getBuilt G.trial L' ((A.trans O.base).get G.bits),
    getBuilt G.test L' (number O.base.fit 1)⟩

end
end OwfCommit.OpeningDevice
