import OwfCommit.Arguments.GraphAccess.Cycle
import OwfCommit.Machines.WordAlgorithms.Data

/-! Recover permutation images from a fixed-width unary prefix. Verify ranges and injectivity before forming a permutation. -/
namespace OwfCommit.GraphAccessPermutation

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift source extended)
open WordAlgorithmSum (numEq)
open GateArithmeticPacket (cat)
open WordAlgorithmPredicate (Checks natEq natLt iteWord transfer)
open WordAlgorithmScan (skip scan wrap field prefixLen)
open WordAlgorithmTrace (record)
open WordAlgorithmSequence (Data)
open HonestImplementationCases (Bit byTest)
open HonestImplementationBits (both len neg)
open VerifierQueryBinary (count)
open VerifierQueryEdge (endpoints Permutation)
open HamiltonianProtocol MatrixGuess
open PublicHashKey IndexedWireHash
open FairTapeMachine (WidthCode)
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

open GraphAccessBasic
open GraphAccessCycle (liftWord)
open WordAlgorithmFrame (leading value)
open GraphWire (encodeVector encodeVertex frame encode)
open private OwfCommit.GraphWire.edgeVector from OwfCommit.Arguments.Graph.GraphWire

def imageAt (h : ℕ) (w : Word) (j : ℕ) := leading (w.tail.drop (h*j))
def witnessAt (h : ℕ) (w : Word) (j : ℕ) := value (skip (w.tail.drop (h*h)) j)
abbrev Good (h : ℕ) (w : Word) : Prop := ∀ i : Fin h, imageAt h w i.val < h ∧
  ∀ j : Fin h, imageAt h w i.val = imageAt h w j.val → i.val = j.val

variable {k : ℕ} {w : Word}

noncomputable def perm (g : Good k w) : Relabeling k :=
  Equiv.ofBijective (fun i => (⟨imageAt k w i.val,(g i).1⟩ : Fin k)) (by
    apply Finite.injective_iff_bijective.mp
    exact fun i j same => Fin.ext ((g i).2 j (congrArg Fin.val same)))

noncomputable def candidate (g : Good k w) : FullResponse k :=
  ⟨perm g,fun e => witnessAt k w (pos e).val⟩

theorem image_prefix {m : ℕ} (v : Fin m → Fin k) (t : Word) (i : Fin m) :
    leading ((encodeVector encodeVertex v ++ t).drop (k*i.val)) = (v i).val := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [encodeVector,List.append_assoc]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero,Nat.mul_zero,List.drop_zero,encodeVertex,List.append_assoc,List.cons_append]
      exact WordAlgorithmFrame.leading_pack _ _
    · have drop (z : Word) : (encodeVertex (v 0) ++ z).drop k = z := by
        simp
      rw [Fin.val_succ,Nat.mul_succ,Nat.add_comm,← List.drop_drop,drop]
      exact ih (Fin.tail v) j

theorem image_encoded (a : FullResponse k) (i : Fin k) :
    imageAt k (encode (.full a)) i.val = (a.π i).val := image_prefix (⇑a.π) _ i

theorem good_encoded (a : FullResponse k) : Good k (encode (.full a)) := by
  intro i
  rw [image_encoded]
  refine ⟨(a.π i).isLt,?_⟩
  intro j eq
  rw [image_encoded] at eq
  exact congrArg Fin.val (a.π.injective (Fin.ext eq))

theorem witness_encoded (a : FullResponse k) (e : Edge k) :
    witnessAt k (encode (.full a)) (pos e).val = a.witness e := by
  have length : (encodeVector encodeVertex (⇑a.π)).length = k*k := by
    simp [GraphWire.encodeVector_length]
  rw [witnessAt,encode,List.tail_cons,← length,List.drop_left]
  have ok := WordAlgorithmFields.nth (OwfCommit.GraphWire.edgeVector a.witness) [] (pos e)
  rw [List.append_nil,OwfCommit.GraphWire.edgeVector,edge_pos] at ok
  exact ok

theorem candidate_encoded (a : FullResponse k) (g : Good k (encode (.full a))) : candidate g = a := by
  have same : perm g = a.π := Equiv.ext (fun i => Fin.ext (image_encoded a i))
  rw [candidate,same,show (fun e : Edge k => witnessAt k (encode (.full a)) (pos e).val) = a.witness from
    funext (witness_encoded a)]

section Compute

variable {X : Type} {r h j : X → ℕ} {u m : X → Word}

theorem image (input : Fits r u) (H : Computes r u (digits h))
    (M : Computes r u m) (I : Computes r u (digits j)) :
    Computes r u (digits fun x => imageAt (h x) (m x) (j x)) :=
  prefixLen input (drop input (M.seq (WordAlgorithmSlice.discard ..)) (times input H I))

theorem readWitness (input : Fits r u) (H : Computes r u (digits h))
    (M : Computes r u m) (I : Computes r u (digits j)) :
    Computes r u (fun x => witnessAt (h x) (m x) (j x)) :=
  field input (drop input (M.seq (WordAlgorithmSlice.discard ..)) (times input H H)) I

theorem good (input : Fits r u) (H : Computes r u (digits h)) (M : Computes r u m) :
    Checks r u (fun x => Good (h x) (m x)) := by
  let p := fun i : Range h => i.1
  have D := room input H
  have K := lift input H H
  have V := liftWord input H M
  have I := GateArithmeticTable.index input H
  have A := image D K V I
  have D' := room D K
  have J := GateArithmeticTable.index D K
  have B := image D' (lift D K K) (liftWord D K V) J
  have Y := natEq D' (lift D K A) B
  have Z := natEq D' (lift D K I) J
  have same := byBit D' Y Z (literal D' [true])
  have matching := allFin (p := fun i : Range h => fun j : Fin (h (p i)) =>
      imageAt (h (p i)) (m (p i)) i.2.val = imageAt (h (p i)) (m (p i)) j.val → i.2.val = j.val)
    D K (by
      apply same.output
      intro z
      by_cases yes : imageAt (h z.1.1) (m z.1.1) z.1.2.val = imageAt (h z.1.1) (m z.1.1) z.2.val <;>
        simp [yes,p])
  exact allFin input H (WordAlgorithmPredicate.and D (natLt D A K) matching)

theorem tableOfPerm (input : Fits r u) (H : Computes r u (digits h)) (M : Computes r u m)
    (g : ∀ x, Good (h x) (m x)) :
    Permutation r u (fun x => perm (g x)) :=
  WordAlgorithmData.vector (e := fun _ => ones) (b := fun x i => (perm (g x) i).val) input H
    (image (room input H) (lift input H H) (liftWord input H M) (GateArithmeticTable.index input H))

end Compute

end OwfCommit.GraphAccessPermutation
