import OwfCommit.Arguments.Initialization.Loop
import OwfCommit.Arguments.Initialization.Channel
import OwfCommit.Machines.WordAlgorithms.Fold

/-! The classical view of a history records its slot width and its number
of entries separately. In particular empty and zero-width slots are handled
without inferring either parameter from the data. -/
namespace OwfCommit.ProverInitializationTape

open ClassicalInteraction HamiltonianProtocol MatrixGuess ArgumentReduction
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift source extended)
open WordAlgorithmSum (numEq)
open GateArithmeticPacket (cat)
open WordAlgorithmPredicate (Checks branch natEq natLt iteWord transfer)
open WordAlgorithmScan (wrap project prefixLen)
open WordAlgorithmTrace (record)
open WordAlgorithmSequence (Data serial)
open HonestImplementationCases (Bit byTest casesOf defaultCase)
open HonestImplementationBits (len)
open ProverInitializationScript (History Script readout)
open RoundSchedulePlan (bytes bytes_length)
open VerifierInputList (Commands)
open VerifierInputLoad (instructions gatesOf)
open FiniteGateSet (basis)
open SharedOpeningProgram (Hardware Query Program adaptivePhysical guarded sourcePhysical)
open SenderMachine (memory width)
open GraphWire (frame)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

theorem bytes_split {k : ℕ} (h : History k) (i : ℕ) :
    bytes h = bytes (h.take i) ++ bytes (h.drop i) := by
  rw [bytes,bytes,bytes,← List.flatMap_append,List.take_append_drop]

theorem bytes_head {k : ℕ} (h : History k) :
    (bytes h ++ List.replicate k false).take k = List.ofFn (h.headD fun _ => false) := by
  cases h with
  | nil => simp [bytes,List.ofFn_const]
  | cons a h =>
    simp only [bytes,List.flatMap_cons,List.headD_cons,List.append_assoc]
    exact List.take_left' List.length_ofFn

theorem padded {k : ℕ} (e : ℕ) (b : Bits k) :
    (List.ofFn b ++ List.replicate e false).take e = List.ofFn (RoundSchedulePlan.pad e b) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_take,List.getElem_ofFn]
    by_cases h : i < k
    · rw [List.getElem_append_left (by simpa using h),List.getElem_ofFn]
      simp only [RoundSchedulePlan.pad,dite_eq_left h]
    · rw [List.getElem_append_right (by simpa using h),List.getElem_replicate]
      simp only [RoundSchedulePlan.pad,dite_eq_right h]

variable {X : Type} {r k m n : X → ℕ} {u : X → Word} {h : ∀ x, History (k x)}

structure Tape (r : X → ℕ) (u : X → Word) {k : X → ℕ} (h : ∀ x, History (k x)) : Prop where
  width : Computes r u (digits k)
  length : Computes r u (digits fun x => (h x).length)
  bits : Computes r u (fun x => bytes (h x))

namespace Tape

theorem restrict {Y : Type} (S : Tape r u h) (p : Y → X) :
    Tape (fun i => r (p i)) (fun i => u (p i)) (fun i => h (p i)) :=
  ⟨S.width.restrict p,S.length.restrict p,S.bits.restrict p⟩

theorem rebase {v : X → Word} (S : Tape r u h) (V : Computes r v u) : Tape r v h :=
  ⟨V.seq S.width,V.seq S.length,V.seq S.bits⟩

theorem first (S : Tape r u h) (input : Fits r u) (M : Computes r u (digits m)) :
    Tape r u (fun x => (h x).take (m x)) := by
  have L := numEq (WordAlgorithmSum.testLt input M S.length M S.length)
    (g := fun x => ((h x).take (m x)).length) (by
      intro x
      rw [List.length_take]
      split
      · rename_i h; exact (min_eq_left h.le).symm
      · rename_i h; exact (min_eq_right (Nat.le_of_not_lt h)).symm)
  refine ⟨S.width,L,(take input S.bits (times input L S.width)).output ?_⟩
  intro x
  rw [bytes_split (h x) (m x)]
  exact List.take_left' (bytes_length _)

theorem rest (S : Tape r u h) (input : Fits r u) (M : Computes r u (digits m)) :
    Tape r u (fun x => (h x).drop (m x)) := by
  have L := numEq (minus input S.length M)
    (g := fun x => ((h x).drop (m x)).length) (fun _ => List.length_drop.symm)
  refine ⟨S.width,L,(drop input S.bits (times input (S.first input M).length S.width)).output ?_⟩
  intro x
  rw [bytes_split (h x) (m x)]
  exact List.drop_left' (bytes_length _)

theorem part (S : Tape r u h) (input : Fits r u) (M : Computes r u (digits m))
    (N : Computes r u (digits n)) : Tape r u (fun x => Script.part (m x) (h x) (n x)) :=
  (S.rest input (times input N M)).first input M

theorem read (S : Tape r u h) (input : Fits r u) (M : Computes r u (digits m)) :
    Computes r u (fun x => List.ofFn ((basis (m x)).symm (readout (m x) (h x)))) := by
  have B := (take input (cat input S.bits (uniformBits input S.width false)) S.width).output
    (w := fun x => List.ofFn ((h x).headD fun _ => false)) (fun x => bytes_head _)
  apply (take input (cat input B (uniformBits input M false)) M).output
  intro x
  rw [padded,readout,Equiv.symm_apply_apply]

end Tape
end
end OwfCommit.ProverInitializationTape
