import OwfCommit.Arguments.Initialization.Capacity

/-! Issuing a sender query and extending a commitment transcript on the
ordinary stack machine. Each accumulated transcript is a record. -/
namespace OwfCommit.ProverInitializationExchange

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

open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open ProverInitializationRow (Public vector table packRows Edges whereAt)
open ProverInitializationTape (Tape)
open ProverInitializationPacket (packValue Present)
open ProverInitializationRepeat (Clocked Info)
open GraphAccessBasic (Traces pos edge_pos)
open VerifierInputReport (save)
attribute [local irreducible] ProtocolGrid.schedule

variable {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
  (C : Code I) (W : WidthCode d) (A : Program R)

local notation "P" => PublicTheorem.protocol I.wire f

variable {X : Type} {r k n j : X → ℕ} {u x c : X → Word} {G : X → GraphInstance}
    {e : ∀ i, Edge (G i).vertices} {t : ∀ i, Commitments (G i).vertices}
    {s : X → Transcript} {h : ∀ i, History (k i)}
    {z : ∀ i, Bits ((PublicTheorem.protocol I.wire f).receiverCoins (n i))}

open ProverInitializationRounds (append exchange rounds)
open ProverInitializationCapacity (ceiling budget charge envelope)
open WordAlgorithmHistory (concat singleton)
open ProverInitializationPacket (saved splitInfo noneInfo transport)

include hf C W in
theorem answer {o : X → Option (Word × Word)}
    (input : Fits r u) (N : Computes r u (digits n)) (T : WordAlgorithmHistory.History r u s)
    (Z : Computes r u (fun i => List.ofFn (z i))) (O : Computes r u (fun i => save (o i))) :
    Present r u (fun _ => record) (fun i => append P (n i) (z i) (s i) (o i)) := by
  apply ProverInitializationPacket.split input (saved O)
  · intro Y p m c eq M K
    have D := input.restrict p
    have R := HonestImplementationReceiver.reply hf C W (z := fun i => z (p i)) D
      (N.restrict p) (T.restrict p) (Z.restrict p) M
    have U := concat D (T.restrict p) (singleton D M R)
    apply (cat D (wrap D U) K).output
    intro i
    dsimp only
    rw [eq i]
    rfl
  · intro Y p eq
    apply (literal (input.restrict p) []).output
    intro i
    dsimp only
    rw [eq i]
    rfl

include hf C W in
theorem visit {i : X → ℕ} {o : X → Option (Transcript × Word)}
    (input : Fits r u) (pub : Public r u n x G j)
    (J : Computes r u (digits fun i => (pos (e i)).val)) (T : Traces r u t)
    (Z : Computes r u (fun i => List.ofFn (z i))) (O : Present r u (fun _ => record) o)
    (H : Tape r u h) :
    Info r u (fun _ => packValue record) (fun a => Script.step
      (exchange A P (n a) (x a) (G a) (k a) (j a) (e a) (t a) (z a)) (i a) (o a)) h := by
  apply splitInfo input O
  · intro Y p v c eq V K
    have D := input.restrict p
    have B := pub.restrict p
    let q := fun i => Query.send (n (p i)) ⟨x (p i),G (p i),j (p i),t (p i),c i,
      memory A.toHardware (n (p i))⟩ (e (p i)) (v i)
    have Q : Computes (fun i => r (p i)) (fun i => u (p i)) (fun i => (q i).encode) :=
      ProverInitializationRow.send (t := fun i => t (p i)) (e := fun i => e (p i)) D B
        (ProverInitializationAccess.memoryWidth A.toHardware D B.time) (T.restrict p) K (J.restrict p) V
    have O' := ProverInitializationAccess.send (q := q) A.toHardware D B.time Q (H.restrict p)
    simp only [eq,Script.step,Option.elim_some]
    exact ⟨O'.gates,answer hf C W (z := fun i => z (p i)) D B.time V (Z.restrict p) O'.value⟩
  · intro Y p eq
    simp only [eq,Script.step,Option.elim_none]
    exact noneInfo (input.restrict p)

include hf C W in
theorem compile (input : Fits r u) (pub : Public r u n x G j)
    (J : Computes r u (digits fun i => (pos (e i)).val)) (T : Traces r u t)
    (Z : Computes r u (fun i => List.ofFn (z i))) (K : Computes r u c) (H : Tape r u h) :
    Info r u (fun _ => packValue record)
      (fun i => rounds A P (n i) (x i) (G i) (k i) (j i) (e i) (t i) (z i) ((P).rounds (n i)) [] (c i)) h := by
  have N := pub.time
  have L := (HonestImplementationPrograms.build f C W input N).total
  apply Clocked.read (m := fun _ => 1) (a := fun i => (P).rounds (n i))
    (e := fun _ => packValue record)
    (f := fun i => Script.step (exchange A P (n i) (x i) (G i) (k i) (j i) (e i) (t i) (z i)))
    (z := fun i => some ([],c i)) _ input H
  refine ⟨number input 1,L,cat input (wrap input (WordAlgorithmHistory.empty input)) K,?_,?_⟩
  · have B := size input N
    have P₁ := (const r 1).add ((size input L).mul
      ((ProverInitializationCapacity.charge_poly C W A.toHardware).compose (a := n) B))
    have P₂ := (fits_of_computes K input).add (B.fuel (guarded A.observer))
    refine ⟨_,ProverInitializationCapacity.envelope_poly P₁ P₂,?_⟩
    intro i a ha w
    have le := ProverInitializationCapacity.transcript_encoded A (n i) (x i) (G i) (k i) (j i)
      (e i) (t i) (z i) (c i) a w
    refine le.trans ?_
    unfold envelope ceiling ProverInitializationCapacity.budget
    gcongr
  · intro Y p v i o w D U _ _ R S
    exact visit hf C W A (i := i) (e := fun a => e (p a)) (t := fun a => t (p a))
      (z := fun a => z (p a)) D ((pub.restrict p).rebase U)
      (U.seq (J.restrict p)) (U.seq (T.restrict p)) (U.seq (Z.restrict p)) R S

end
end OwfCommit.ProverInitializationExchange
