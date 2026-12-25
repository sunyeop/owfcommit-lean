import V19GuessProofCapture
import V19GuessProofEnvelope
import V19GuessProofReplay
import V19GuessProofSource

/-! Generate a source-to-mask path and subsequently the fresh independent root continuation. -/
namespace OwfCommit.V19GuessProofResume

open ClassicalInteraction Matrix CompilerTarget TwoPhaseCommitment
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofSlice
open V19RoutineProofBit V19RoutineProofSub
open V19RoutineProofHistory (History)
open V19HonestProofCases (Bit)
open V19FairTapeMachine (WidthCode)
open V19PublicKey V19IndexedWireHash
open V19UniformSender (Program width)
open V19FiniteGateSet (basis)
open scoped Classical
noncomputable section
set_option maxHeartbeats 220000
set_option maxRecDepth 2200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule
open V19ResponderProofOption (encode)
open V19ResponderProofData (Serves Access Slots)
open V19ResponderProofCompose (fixed transform)
open V19RoutineProofScan (project wrap)
open V19RoutineProofTrace (record)
open V19UniformSender (interpreter memory)
open V19GuessProofPrefix (Place step span)
open V19SendProofPlan (send)
open private OwfCommit.V19NativeTrial.destination from V19NativeTrial
open V19CircuitProofPacket (cat)
open V19GuessProofFrame (place placeData format parse unpack report reportData sent)
open V19RoutineProofRelease
open V19FlowProofPlan (Plan)
open V19ResponderProofLocal (bind constant)
open V19ResponderProofCompose (thenDo)
open V19EndProofScript (Row Static first)
open V19FlowProofLocal (action)
open V19GuessProofBody (Body Built)
open V19GuessProofBranch (bool unit follow verify detect phase either route)
open V19GuessProofBody (test run)
open V19GuessProofRead (result)
open V19GuessProofTerminal (terminal)
open V19SendProofPlan (prepare read)
open V19GuessProofSize (sizeOfPlace)
open V19GuessProofBody (cost Clean)
open V19GuessProofTerminal (Good)
open V19RoutineProofGrowth
open V19StackProofCompose
open V19GuessProofBank (Outputs Bank)
open V19GuessProofRoot (remaining path Safe)
open V19GuessProofSize (sizeOfRecord increment launch many)
open V19GuessProofDomain (Lands)
open V19GuessProofSafe (cap)
open V19GuessProofRoot (trial last)
open V19GuessProofLink (link peel)
open V19RoutineProofMul (times)
open V19PreKeyExecution (boundary)
open V19GuessProofSource (Valid tail plan count)
open V19GuessProofEnvelope (entry)
open V19GuessProofMask (Mask len)
open V19GuessProofFrame (packet packetData)

variable {X : Type} {r n k l : X → ℕ} {u c : X → Word} {t : X → Transcript}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (A : Program) {D : Outputs A n}
    {b : ∀ x, Fin ((V19Grid.schedule I.wire f).componentsPred (n x)+1)}
    {i : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x))}
    {z : ∀ x, Bits ((V19PublicTheorem.protocol I.wire f).receiverCoins (n x))}

local notation "S₀" => V19Grid.schedule I.wire f
local notation "R₀" => V19Abort.rule I.wire f

local notation "P₀" => V19PublicTheorem.protocol I.wire f

variable (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) {negate : X → Bool}

variable {normal : ∀ x, (V19Grid.schedule I.wire f).normal (n x) = true}
    (B : Bank I f A n b r u l k D)
    (bound : ∀ x, entry I d A (n x) (len I f (n x) (normal x) (i x))
      (remaining (V19Grid.schedule I.wire f) (V19Abort.rule I.wire f) (n x) (i x))
      (t x) (c x) ≤ l x)

include B bound in
theorem valid (input : Fits r u) (x : X) :
    Valid I f A (n x) (k x) (normal x) (b x) (i x) (D x) (t x) (c x) := by
  refine ⟨B.room x,?_⟩
  intro r u m w H y
  have e := (V19GuessProofEnvelope.bound I f A (n x) (k x) (normal x) (i x) (t x) (c x) r H).trans
    (bound x)
  let p := fun _ : Unit => x
  have bnk := V19GuessProofSafe.pull A B ((Access.same input).restrict p)
  exact V19GuessProofSafe.safe A (i := fun _ : Unit => i x) (t := fun _ => u)
    (m := fun _ => m) (c := fun _ => w) bnk (fun _ => e) () _

include hf C W B bound in
theorem serveTape {y : ∀ x, Bits (V19CoinProofRoot.width I f (n x) (normal x) (i x)+1)}
    (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val)) (T : History r u t)
    (U : Computes r u c) (G : Bit r u negate) (Z : Computes r u (fun x => List.ofFn (z x)))
    (Y : Computes r u (fun x => List.ofFn (y x))) :
    Serves r u (fun x => V19GuessProofSource.fixed I f A (n x) (k x) (normal x) (i x) (negate x)
      (D x) (t x) (c x) (z x) (y x)) (fun x => count I f (n x) (normal x) (i x)) (fun _ => bool) := by
  have L := (V19GuessProofCapture.clocks (f := f) (i := i) (normal := normal) C W input N J).2.2
  have P := V19GuessProofCapture.serves A (i := i) (normal := normal) (z := z)
    hf C W input N B.width J T U Z
  let Q := fun x a => tail I f A (n x) (k x) (normal x) (i x) (negate x) (D x) a (y x)
  have F : Serves r u (fun x => Q x none) (fun x => V19GuessProofAtRoot.count I f (n x) R₀ (i x))
      (fun _ => bool) :=
    V19ResponderProofCompose.fixed (v := fun x => y x 0) (peel (z := y) input Y).1
  refine link Q (a := packetData) P B.width (plus input L (number input 1)) F ?_
  intro Y' s w a o R E V
  obtain ⟨H,D₀⟩ := project (v := fun j => record (o j).1)
    (w := fun j => reportData (o j).2) R.fit E
  obtain ⟨M,C'⟩ := unpack (p := fun j => (o j).2) R.fit D₀
  refine V19GuessProofReplay.serves A (normal := fun j => normal (a j)) (i := fun j => i (a j))
    (t := fun j => (o j).1) (m := fun j => (o j).2.1) (c := fun j => (o j).2.2)
    (y := fun j => y (a j)) hf C W (V19GuessProofSafe.pull A B R) ?_
    R.fit (R.get N) (R.get J) H M C' (R.get G) (R.get Y)
  intro j
  exact (V19GuessProofEnvelope.bound I f A (n (a j)) (k (a j)) (normal (a j)) (i (a j))
    (t (a j)) (c (a j)) (z (a j)) (V j)).trans (bound (a j))

theorem partition {e v : X → ℕ} {q : ∀ x, Bits (e x + v x)}
    (input : Fits r u) (E : Computes r u (digits e))
    (Q : Computes r u (fun x => List.ofFn (q x))) :
    Computes r u (fun x => List.ofFn ((Fin.appendEquiv (e x) (v x)).symm (q x)).1) ∧
    Computes r u (fun x => List.ofFn ((Fin.appendEquiv (e x) (v x)).symm (q x)).2) := by
  let a := fun x => ((Fin.appendEquiv (e x) (v x)).symm (q x)).1
  let b := fun x => ((Fin.appendEquiv (e x) (v x)).symm (q x)).2
  have eq (x : X) : List.ofFn (q x) = List.ofFn (a x) ++ List.ofFn (b x) := by
    rw [← List.ofFn_fin_append]
    exact congrArg List.ofFn ((Fin.appendEquiv (e x) (v x)).apply_symm_apply (q x)).symm
  constructor
  · apply (take input Q E).output
    intro x
    rw [eq]
    simpa only [List.length_ofFn] using List.take_left (l₁ := List.ofFn (a x)) (l₂ := List.ofFn (b x))
  · apply (drop input Q E).output
    intro x
    rw [eq]
    simpa only [List.length_ofFn] using List.drop_left (l₁ := List.ofFn (a x)) (l₂ := List.ofFn (b x))

include hf C W B bound in
theorem serves {q : ∀ x, Bits (V19CoinProofSource.width I f (n x) (normal x) (i x) +
      (V19CoinProofRoot.width I f (n x) (normal x) (i x)+1))}
    (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val)) (T : History r u t)
    (U : Computes r u c) (G : Bit r u negate) (Q : Computes r u (fun x => List.ofFn (q x))) :
    Serves r u (fun x => plan I f A (n x) (k x) (normal x) (i x) (negate x) (D x)
      (t x) (c x) (q x)) (fun x => count I f (n x) (normal x) (i x)) (fun _ => bool) := by
  have E := V19CoinProofSource.size (f := f) (normal := normal) (i := i) C W input N J
  let split := fun x => (Fin.appendEquiv (V19CoinProofSource.width I f (n x) (normal x) (i x))
    (V19CoinProofRoot.width I f (n x) (normal x) (i x)+1)).symm (q x)
  obtain ⟨Z,Y⟩ := partition (q := q) input E Q
  have H := V19CoinProofSource.emit (f := f) (normal := normal) (i := i)
    (z := fun x => (split x).1) C W input N J Z
  exact serveTape A (normal := normal) (i := i) (y := fun x => (split x).2)
    (z := fun x => V19CoinProofSource.tape I f (n x) (normal x) (i x) (split x).1)
    hf C W B bound input N J T U G H Y

end
end OwfCommit.V19GuessProofResume
