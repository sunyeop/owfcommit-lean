import V19BootProofPacket
import V19BootProofEdges
import V19HonestProofReceiver

/-! Size bounds for replaying a transcript and updating the commitment table.
The observer clock and the honest reply bound also cover malformed tapes. -/
namespace OwfCommit.V19BootProofCapacity

open ClassicalInteraction HamiltonianProtocol MatrixGuess ArgumentReduction
open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofTable (room lift source extended)
open V19RoutineProofSum (numEq)
open V19CircuitProofPacket (cat)
open V19RoutineProofPredicate (Checks branch natEq natLt iteWord transfer)
open V19RoutineProofScan (wrap project prefixLen)
open V19RoutineProofTrace (record)
open V19RoutineProofSequence (Data serial)
open V19HonestProofCases (Bit byTest casesOf defaultCase)
open V19HonestProofBits (len)
open V19BootProofScript (History Script readout)
open V19ScheduleProofPlan (bytes bytes_length)
open V19DecodeProofList (Commands)
open V19DecodeProofLoad (instructions gatesOf)
open V19FiniteGateSet (basis)
open V19SharedOpeningProgram (Hardware Query Program adaptivePhysical guarded sourcePhysical)
open V19UniformSender (memory width)
open GraphWire (frame)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19BootProofRow (Public vector table packRows Edges whereAt)
open V19BootProofTape (Tape)
open V19BootProofPacket (packValue Present)
open V19BootProofRepeat (Clocked Info)
open V19GuardProofBasic (Traces pos edge_pos)
open V19DecodeProofReport (save)
attribute [local irreducible] V19Grid.schedule

variable {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
  (C : Code I) (W : WidthCode d) (A : Program R)

local notation "P" => V19PublicTheorem.protocol I.wire f

open V19RoutineProofTrace (body item body_append)
open V19BootProofRounds (exchange rounds)
open V19BootProofEdges (one edges)
open V19HonestReplyWidth (bound reply_length)

def budget (H : Hardware) (n : ℕ) := (guarded H.observer).fuel n

def charge (I : Index F) (d : ℕ → ℕ) (H : Hardware) (n : ℕ) :=
  2 * budget H n + 2 * bound I.wire d n + 3

def ceiling (I : Index F) (d : ℕ → ℕ) (H : Hardware) (n a : ℕ) := 1 + a * charge I d H n

def envelope (len c : ℕ) := 2 * len + 1 + c

theorem width_poly {w : ℕ → ℕ} (W : WidthCode w) : Poly id w := by
  have input : Fits id (digits id) := fit.mpr (self _)
  exact size input (V19RoutineProofWidth.invoke W input (identity _ _))

theorem charge_poly (C : Code I) (W : WidthCode d) (H : Hardware) : Poly id (charge I d H) := by
  have rep : Poly id (bound I.wire d) := V19HonestReplyWidth.polynomial_index I
    (width_poly C.indexWidth) (width_poly C.inputWidth) (width_poly W)
  exact (((const _ 2).mul ((self id).fuel (guarded H.observer))).add ((const _ 2).mul rep)).add (const _ 3)

theorem envelope_poly {X : Type} {r a c : X → ℕ} (L : Poly r a) (K : Poly r c) :
    Poly r (fun i => envelope (a i) (c i)) :=
  (((const _ 2).mul L).add (const _ 1)).add K

theorem envelope_le {Y : Type} {e : Y → Word} {v : Y} {c : Word} {a k : ℕ}
    (L : (e v).length ≤ a) (K : c.length ≤ k) :
    (packValue e (some (v,c))).length ≤ envelope a k := by
  simp only [packValue,List.length_append,GraphWire.frame_length,envelope]
  omega

theorem append (s : Transcript) (m w : Word) :
    (record (s ++ [(m,w)])).length = (record s).length + (2*m.length+2*w.length+3) := by
  simp only [record,pack_len,List.length_append,List.length_cons,List.length_nil,body_append]
  simp only [body,List.flatMap_cons,List.flatMap_nil,item,List.append_nil,List.length_append,
    GraphWire.frame_length]
  omega

variable (n : ℕ) (x : Word) (G : GraphInstance) (k j : ℕ) (e : Edge G.vertices)
  (t : Commitments G.vertices) (r : Bits ((V19PublicTheorem.protocol I.wire f).receiverCoins n))
  (c : Word)

local notation "H" => A.toHardware

theorem transcript (a : ℕ) (h : History k) (s : Transcript) (z : Word)
    (eq : (rounds A P n x G k j e t r a [] c).value h = some (s,z)) :
    (record s).length ≤ ceiling I d H n a ∧ z.length ≤ c.length + budget H n := by
  induction a generalizing s z with
  | zero =>
    change some ([],c) = some (s,z) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact ⟨by simp [ceiling,record,body],Nat.le_add_right _ _⟩
  | succ a ih =>
    let S := rounds A P n x G k j e t r a [] c
    let l := Script.part 1 h a
    change (Script.step (exchange A P n x G k j e t r) a (S.value h)).value l = some (s,z) at eq
    cases prev : S.value h with
    | none => rw [prev] at eq; contradiction
    | some sc =>
      obtain ⟨v,z₀⟩ := sc
      obtain ⟨len,_⟩ := ih v z₀ prev
      rw [prev] at eq
      let q := Query.send n ⟨x,G,j,t,z₀,memory H n⟩ e v
      change ((V19BootProofChannel.channel H n k q).value l).map
        (fun (m,c') => (v ++ [(m,(P).reply n r v m)],c')) = some (s,z) at eq
      obtain ⟨⟨m,z'⟩,sent,res⟩ := Option.map_eq_some_iff.mp eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj res
      obtain ⟨msg,ctrl⟩ := V19BootProofChannel.stamp H n k q l sent
      have ans := reply_length I.wire f n r v m
      refine ⟨?_,ctrl.trans (Nat.le_add_left _ _)⟩
      rw [append,ceiling,Nat.succ_mul a]
      change m.length ≤ budget H n at msg
      rw [ceiling] at len
      unfold charge at len ⊢
      omega

theorem transcript_encoded (a : ℕ) (h : History k) :
    (packValue record ((rounds A P n x G k j e t r a [] c).value h)).length ≤
      envelope (ceiling I d H n a) (c.length + budget H n) := by
  cases eq : (rounds A P n x G k j e t r a [] c).value h with
  | none => exact Nat.zero_le _
  | some sc =>
    obtain ⟨v,z⟩ := sc
    have le := transcript A n x G k j e t r c a h v z eq
    exact envelope_le le.1 le.2

end
end OwfCommit.V19BootProofCapacity
