import OwfCommit.Machines.WordAlgorithms.Fold
import OwfCommit.Protocol.HonestImplementation.Toeplitz

/-! Exact reverse substitution with a success tag, including empty labels and invalid rows. -/
namespace OwfCommit.HonestImplementationBack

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
open HonestImplementationToeplitz (asBits view)
open WordAlgorithmFold (fold)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def growAt {n : ℕ} (p : ℕ) (c : Bool) (w : Word) (s : Bits n) : Word :=
  match decodeRow n p w with
  | none => []
  | some h => true :: (c.xor (innerProduct h s)) :: List.ofFn s

def grow (p : ℕ) (c : Bool) (w s : Word) := growAt p c w s.get

theorem grow_ofFn {n : ℕ} (p : ℕ) (c : Bool) (w : Word) (s : Bits n) :
    grow p c w (List.ofFn s) = growAt p c w s := by
  have general (v : Word) (e : v.length = n) :
      grow p c w v = growAt p c w (sized v e) := by
    subst n
    rfl
  rw [general _ List.length_ofFn]
  apply congrArg (growAt p c w)
  exact List.ofFn_injective (of_sized ..)

def back (p : ℕ) (e : Message × Message) (v : Word) : Word :=
  match e.1, v with
  | [c],true::s => grow p c e.2 s
  | _,_ => []

def solve (p : ℕ) (t : Transcript) (z : Word) : Word :=
  match decodeFrom t.length z.length p t with
  | some d => true :: List.ofFn (lookup d z.get)
  | none => []

theorem solve_size (p : ℕ) (t : Transcript) (z : Word) :
    (solve p t z).length ≤ z.length + t.length + 1 := by
  unfold solve
  split <;> simp

theorem solve_nil (p : ℕ) (z : Word) : solve p [] z = true :: z := by
  simp [solve,decodeFrom,lookup]

theorem solve_cons (p : ℕ) (e : Message × Message) (t : Transcript) (z : Word) :
    solve p (e::t) z = back p e (solve (p+1) t z) := by
  rcases e with ⟨(_|⟨c,(_|⟨a,b⟩)⟩),w⟩
  · simp [solve,decodeFrom,back]
  · cases h : decodeFrom t.length z.length (p+1) t with
    | none =>
      cases g : decodeRow (z.length+t.length) p w <;> simp [solve,decodeFrom,back,g,h]
    | some d =>
      cases g : decodeRow (z.length+t.length) p w <;>
        simp [solve,decodeFrom,back,h,g,grow_ofFn,growAt,lookup,List.ofFn_succ,cons]
  · simp [solve,decodeFrom,back]

theorem erase (t : Transcript) (z : Word) :
    (solve 0 t z).drop 1 = NativeTreeProtocol.lookup t z := by
  cases h : decodeFrom t.length z.length 0 t <;>
    simp [solve,NativeTreeProtocol.lookup,wireLookup,h,decodeBits]
  rfl

def partialResult (t : Transcript) (z : Word) (j : ℕ) :=
  solve (t.length-j) (t.drop (t.length-j)) z

theorem initial (t : Transcript) (z : Word) : partialResult t z 0 = true::z := by
  simp [partialResult,solve_nil]

theorem advance (t : Transcript) (z : Word) (j : Fin t.length) :
    partialResult t z (j.val+1) =
      back j.rev.val (t.get j.rev) (partialResult t z j.val) := by
  have e : t.length-j.val = j.rev.val+1 := by simp only [Fin.val_rev]; omega
  have k : t.length-(j.val+1) = j.rev.val := by omega
  unfold partialResult
  rw [e,k,List.drop_eq_getElem_cons j.rev.isLt,solve_cons]
  rfl

theorem finish (t : Transcript) (z : Word) :
    (partialResult t z t.length).drop 1 = NativeTreeProtocol.lookup t z := by
  simpa [partialResult] using erase t z

end OwfCommit.HonestImplementationBack
