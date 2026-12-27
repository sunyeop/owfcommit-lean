import OwfCommit.Recording.RootCircuit.Trial
import OwfCommit.Recording.RootCircuit.Receiver
import OwfCommit.Recording.RootCircuit.Continuation
import OwfCommit.Opening.SenderCircuit.Uniform
import OwfCommit.Recording.GuessCircuit.Span

/-! Assemble the controller code for both post-mask trial families.
The elementary sender exchange and suffix code are independent of the
terminal decoder. -/
namespace OwfCommit.RootCircuitPublic

open ClassicalInteraction NativeSenderOpening TwoPhaseCommitment ProverInstruments
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub
open ResponseSamplerData (Serves Access)
open ResponseSamplerOption (encode)
open TrialSubspace (Run)
open RootCircuitTrial (trial length tail)
open RootCircuitContinuation (after_serves terminal_serves)
open GuessCircuitPrefix (Place step span)
open SenderMachine (memory width interpreter)
open PublicHashKey (Index)
open KeyInjection (Tape)
open TrialDilation (destination)
open FairTapeMachine (WidthCode)
open IndexedWireHash (Code)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

attribute [local irreducible] ProtocolGrid.schedule
variable {X : Type} {r k n l : X → ℕ} {u : X → Word}
  {β : X → Type} {enc : ∀ x, β x → Word}
  {F : NativeTargetHash.Family} {d : ℕ → ℕ} {I : Index F} {f : FunctionFamily d}
  {i : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x))}
  {h : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true}
  (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
  (C : Code I) (W : WidthCode d) (A : SenderMachine.Program)

  {t : X → Transcript} {m c : X → Message}

open GuessCircuitFrame (place placeData)
open WordAlgorithmHistory (History)
local notation "S" => ProtocolGrid.schedule I.wire f
local notation "R" => ExchangeGrammar.rule I.wire f
local notation "P₀" => PublicTheorem.protocol I.wire f

include hf C W in
theorem serves
    (bound : ∀ x, A.gates.fuel (n x) ≤ k x)
    (fit : ∀ x, RootCircuitDraw.Fits I f (n x) (i x) (h x) (k x))
    (abort : ∀ x, β x)
    (last : ∀ x, Tape S (n x) → Transcript → Message →
      Run (β x) (memory A (n x)) (k x) (l x))
    (input : Fits r u) (N : Computes r u (digits n)) (K : Computes r u (digits k))
    (J : Computes r u (digits fun x => (i x).val))
    (T : History r u t) (M : Computes r u m) (U : Computes r u c)
    (stop : Computes r u (fun x => enc x (abort x)))
    (finish : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (a : Y → X)
      (b : ∀ y, Tape S (n (a y))) (t' : Y → Transcript) (c' : Y → Message),
      Access r u s v a → Computes s v (fun y => List.ofFn (b y)) →
        History s v t' → Computes s v c' →
        Serves s v (fun y => (last (a y) (b y) (t' y) (c' y)).plan)
          (fun y => l (a y)) (fun y => enc (a y))) :
    Serves r u (fun x => (trial I f R A (n x) (i x) (h x) (bound x) (fit x)
      (abort x) (last x) (t x) (m x) (c x)).plan)
      (fun x => length I f R (n x) (i x) (l x)) enc := by
  have cal := HonestImplementationPrograms.build f C W input N
  have D : Computes r u (digits fun x => BranchExecution.answerAt S (n x) (i x)) :=
    plus input (plus input (times input J cal.span) cal.first) (number input 1)
  have L : Computes r u (digits fun x => tail I f R (n x) (i x)) :=
    minus input cal.total (plus input D (number input 1))
  have sizes := (SenderCircuitUniform.sizes A input N).1
  apply RootCircuitReceiver.serves (enc := enc)
    (l := fun x => 1+(tail I f R (n x) (i x)+l x)) C W fit
    (fun x => RootCircuitTrial.fixed I f R A (n x) (i x) (bound x)
      (abort x) (last x) (t x) (m x) (c x))
    input sizes K N J
  intro Y s v a z H Z
  have Z₀ := GuessCircuitStep.start hf C W (z := z) H.fit (H.get N) Z
    (H.get T) (H.get M) (H.get U)
  have F₀ := GuessCircuitStep.serves hf C W A (z := z) H.fit (H.get N) (H.get K)
    (H.get D) Z Z₀
  refine after_serves (l := fun y => l (a y))
    (off := fun y => BranchExecution.answerAt S (n (a y)) (i (a y))+1)
    (len := fun y => tail I f R (n (a y)) (i (a y))) (enc := fun y => enc (a y))
    (fun y => bound (a y)) (fun y => abort (a y)) (fun y => last (a y) (z y))
    H.fit (H.get K) (H.get L) F₀ ?_ ?_
  · intro B q w b p G V
    have J₀ := plus G.fit ((H.trans G).get D) (number G.fit 1)
    exact GuessCircuitSpan.serves hf C W A (z := fun x => z (b x)) (v := p) G.fit
      ((H.trans G).get N) ((H.trans G).get K) J₀ ((H.trans G).get L) (G.get Z) V
  · intro B q w b p G V
    refine terminal_serves (a := p) (code := placeData) G.fit ((H.trans G).get stop) V ?_
    intro B' q' w' g y O Y₀
    obtain ⟨T₀,U₀⟩ := GuessCircuitFrame.parse (p := y) O.fit Y₀
    exact finish _ (fun x => z (b (g x))) _ _ ((H.trans G).trans O)
      ((G.trans O).get Z) T₀ U₀

end
end OwfCommit.RootCircuitPublic
