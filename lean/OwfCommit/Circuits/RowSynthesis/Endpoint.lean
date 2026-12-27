import OwfCommit.Circuits.RowSynthesis.Report
import OwfCommit.Circuits.RowSynthesis.Procedure

/-! A single uniform controller serves both physical row plans. The
caller may supply any slot width. At widths covering the computed
bill the plans are bounded and realize the desired row exactly. -/
namespace OwfCommit.RowSynthesisEndpoint

open ClassicalInteraction
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin
open SenderMachine (Program)
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open PivotCircuitView (Fields)
open RowSynthesisNative (Inputs Accuracy)
open RowSynthesisCoin (Coin)
open RowSynthesisLayout (Num)
open RowSynthesisCodec (output)
open RowSynthesisProcedure (commands measured)
open ResponseSamplerData (Access Slots Serves)
open RoundSchedulePlan (bytes pad)
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] RowSynthesisCalls.capacity

export RowSynthesisPlan (plan word post space bill growth bounded live space_le)
export RowSynthesisProcedure (cost)

variable {X Z : Type} {r : X → ℕ} {u : X → Word} {s : Z → ℕ} {v : Z → Word}
    {z : X → Fields} {c : X → Coin} {b : X → ℕ} {g : Z → X}

theorem inputs (H : Inputs r u z) (D : Access r u s v g) :
    Inputs s v (fun i => z (g i)) :=
  ⟨D.fit,D.get H.security,D.get H.offset,D.get H.position,D.get H.row,
    D.get H.transcript,D.get H.control⟩

theorem accuracy (R : Accuracy r u c b) (D : Access r u s v g) :
    Accuracy s v (fun i => c (g i)) (fun i => b (g i)) :=
  ⟨D.get R.flips,D.get R.total,D.get R.inverse,fun i => R.positive (g i)⟩

theorem sample {k : X → ℕ} {h : ∀ x, List (Bits (k x))} (G : Slots r u h)
    (K : Num r u k) (fit : Fits r u) (one : ∀ x, 0 < (h x).length) :
    Computes r u (fun x => List.ofFn ((h x).headD (fun _ => false))) := by
  apply (WordAlgorithmSlice.take fit G.data K).output
  intro x
  have ok := one x
  change (bytes (h x)).take (k x) = List.ofFn ((h x).headD (fun _ => false))
  cases e : h x with
  | nil => simp [e] at ok
  | cons b t =>
    change (List.ofFn b ++ bytes t).take (k x) = List.ofFn b
    rw [List.take_left' List.length_ofFn]

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (P : BitProtocol) (A : Program)
    {k : X → ℕ} {use : X → Bool} {y : ∀ x, Bits ((z x).w+1)}
    (H : Inputs r u z) (R : Accuracy r u c b)
    (U : Computes r u (fun x => [use x])) (Y : Computes r u (fun x => List.ofFn (y x)))
    (K : Num r u k)

include H R U Y K in
theorem serves : Serves r u
    (fun x => plan hf C W P A (z x) (c x) (b x) (use x) (y x) (k x))
    (fun _ => 1) (fun _ => output) := by
  constructor
  · intro Z s v g h D _ _
    apply (D.get (commands hf C W P A H R U Y)).output
    intro i
    simp [RowSynthesisPlan.word_eq,VerifierInputLoad.gatesOf]
  · intro Z s v g h D G one
    have E := D.get (measured hf C W P A H R)
    have T := SenderCircuitObserver.resize
      (e := fun i => space hf C W P A (z (g i)) (c (g i)) (b (g i)))
      (fun i => (h i).headD (fun _ => false)) D.fit E
      (sample G (D.get K) D.fit (fun i => by rw [one i]; exact Nat.one_pos))
    apply (RowSynthesisReport.uniform hf C W P A (inputs H D) (accuracy R D)
      (D.get U) (D.get Y) T).output
    intro i
    simp only [RowSynthesisPlan.output_eq]

end
end OwfCommit.RowSynthesisEndpoint
