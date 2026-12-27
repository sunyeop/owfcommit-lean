import OwfCommit.Protocol.HonestImplementation.Gate

/-! Length checks for the opening prefix, and the exact single-bit packet used in branch one. -/
namespace OwfCommit.HonestImplementationPacket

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
open HonestImplementationCases (Some Bit byTest andThen casesOf defaultCase bindFlag flag yes no)
open HonestImplementationPeek (single)
open TwoPhaseCommitment.CopySetup (Header parseHeader maskKey firstPart secondPart)
open HonestImplementationEnvelope (frontOk headOk key_flag key_read header_flag header_read)
open HonestImplementationHeaders (Widths Fields rebase)
open TreeOpeningCodec (firstEncode treeEncode firstDecode secondDecode)
open HonestImplementationPublic (original root)
open HonestImplementationView (later)
open HonestImplementationCodec (Canonical)
open HonestImplementationStamp (template)
open NativeHonestTree (Shape NodeSpec guardedWire)
open HonestImplementationGuard (Blueprint)
open PublicHashKey IndexedWireHash
open HonestImplementationSetup (Ready)
open HonestImplementationCodec (first_restore second_restore)
open HonestImplementationGate (Encoded rootBits decodeFirst extract wireFirst decodeSecond afterSecond)
open TwoPhaseCommitment.CopySetup (checkedFirst recordedFirst)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.TwoPhaseCommitment.CopySetup.parseMasked from OwfCommit.Commitment.TwoPhaseCommitment

theorem split_eq {n : ℕ} {v w u : Word} (h : takeExact n w = some (u,v)) :
    w.take n = u ∧ w.drop n = v := by
  rw [exact_take] at h
  split at h
  · exact Prod.mk.inj (Option.some.inj h)
  · contradiction

theorem prefix_eq {n : ℕ} {v w : Word} {y : Bits n}
    (h : takeExact n w = some (v,[])) (ok : decodeBits n v = some y) :
    w.take n = List.ofFn y :=
  (split_eq h).1.trans (CopySetup.decodeBits_word ok)

theorem masked_flag {H : Primitives} {n : ℕ} (S : CopySetup H n) (w : Word) :
    (S.parseMasked w).isSome = decide (w.length = S.seedWidth+1) := by
  rw [OwfCommit.TwoPhaseCommitment.CopySetup.parseMasked,exact_take]
  by_cases e : S.seedWidth ≤ w.length
  · rw [ite_eq_left e]
    have h : (w.take S.seedWidth).length = S.seedWidth := by simp [e]
    have l := List.length_drop (l := w) (i := S.seedWidth)
    generalize w.drop S.seedWidth = t at l ⊢
    rcases t with _|⟨b,(_|⟨a,u⟩)⟩
    · simp only [List.length_nil] at l
      rw [decide_eq_false (by omega : w.length ≠ S.seedWidth+1)]
      rfl
    · simp only [List.length_cons,List.length_nil] at l
      rw [decide_eq_true (by omega : w.length = S.seedWidth+1)]
      simp only [decodeBits,dite_eq_left h]
      rfl
    · simp only [List.length_cons] at l
      rw [decide_eq_false (by omega : w.length ≠ S.seedWidth+1)]
      rfl
  · rw [ite_eq_right e,decide_eq_false (by omega : w.length ≠ S.seedWidth+1)]
    rfl

theorem masked_data {H : Primitives} {n : ℕ} (S : CopySetup H n) {w : Word}
    {z : Bits S.seedWidth × Bool} (h : S.parseMasked w = some z) :
    w.take S.seedWidth = List.ofFn z.1 ∧ w.drop S.seedWidth = [z.2] := by
  rw [OwfCommit.TwoPhaseCommitment.CopySetup.parseMasked] at h
  cases e : takeExact S.seedWidth w with
  | none => simp [e] at h
  | some p =>
    rcases p with ⟨v,(_|⟨b,(_|⟨a,t⟩)⟩)⟩ <;> rw [e] at h <;> try contradiction
    cases g : decodeBits S.seedWidth v with
    | none => simp [g] at h
    | some y =>
      simp only [g,Option.map_some,Option.some.injEq] at h
      subst z
      exact ⟨(split_eq e).1.trans (CopySetup.decodeBits_word g),(split_eq e).2⟩

variable {X : Type} {r n a b s d : X → ℕ} {u v w : X → Word} {t : X → Transcript}
    {H : X → Primitives} {S : ∀ x, CopySetup (H x) (n x)}
    {T : ∀ x, TreeCode (H x) (n x) (a x) (b x) (s x) (d x)}
    {h : ∀ x, Header (n x) (S x).keyWidth}

theorem split (input : Fits r u) (N : Computes r u (digits n)) (W : Computes r u w) :
    Some r u (fun x => takeExact (n x) (w x)) := by
  apply (natLt input N (plus input (len input W) (number input 1))).output
  intro x
  simp only [exact_take,Nat.lt_succ_iff]
  split
  · rename_i yes
    rw [decide_eq_true yes]
    rfl
  · rename_i no
    rw [decide_eq_false no]
    rfl

theorem masked (input : Fits r u) (D : Widths r u S a b) (W : Computes r u w) :
    Some r u (fun x => (S x).parseMasked (w x)) :=
  (natEq input (len input W) (plus input D.seed (number input 1))).output
    (fun _ => congrArg (fun b => [b]) (masked_flag ..).symm)

theorem mask (input : Fits r u) {y : ∀ x, Bits (n x+1)} {b : X → Bool}
    (Y : Computes r u (fun x => List.ofFn (y x))) (B : Bit r u b) :
    Computes r u (fun x => List.ofFn (maskBit (y x) (b x))) := by
  have L := minus input (width input Y) (number input 1)
  have Z := cat input B (uniformBits input L false)
  let m := fun x (i : Fin (n x+1)) => if i.val = 0 then b x else false
  have V : Computes r u (fun x => List.ofFn (m x)) := by
    apply Z.output
    intro x
    rw [List.ofFn_succ]
    simp [m,List.ofFn_const]
  exact xorWords input Y V

end OwfCommit.HonestImplementationPacket
