import OwfCommit.Recording.ParentCircuit.Codec
import OwfCommit.Recording.ParentCircuit.Space
import OwfCommit.Extraction.JobIntervals.Step
import OwfCommit.Protocol.HonestImplementation.Replies

/-! Each parent row uses a draw followed by the two native sends. -/
namespace OwfCommit.ParentCircuit

open ClassicalInteraction
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin
open WordAlgorithmMul (times)
open WordAlgorithmRelease (literal)
open WordAlgorithmHistory (History)
open WordAlgorithmTrace (record)
open GateArithmeticPacket (cat)
open WordAlgorithmScan (wrap project)
open WordAlgorithmSequence (Data serial)
open HonestImplementationLayout (code)
open ResponseSamplerData (Access Serves)
open ResponseSamplerOption (encode byCode failed)
open HonestSuffixCode (point sent)
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open SenderMachine (Program)
open ResponseSamplerCompose (thenDo transform)
open TargetReductionSchedule (Num)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

open ResponseSamplerLoop (Iterate)
open WordAlgorithmSequence (count)

variable {X : Type} {r n k j z i : X → ℕ} {u : X → Word} {q : X → Cursor}
    {l : X → Schedule}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (A : Program)

local notation "rule₀" => ExchangeGrammar.rule I.wire f

theorem cost_code (input : Fits r u) (N : Num r u n) (K : Num r u k) :
    Num r u (fun x => cost A (n x) (k x)) :=
  times input (number input 24)
    (plus input (plus input (SenderCircuitUniform.sizes A input N).2.2.1 K) (number input 1))

theorem slot_code (input : Fits r u) (L : Data r u (fun _ => code) l)
    (J : Num r u i) (hi : ∀ x, i x < (l x).length) :
    Num r u (fun x => (slot (l x) (i x)).1) ∧ Num r u (fun x => (slot (l x) (i x)).2) := by
  have B := WordAlgorithmSequence.get (i := fun x => ⟨i x,hi x⟩) input L J
  exact HonestImplementationReplies.extract (z := fun x => slot (l x) (i x)) input
    (B.output fun x => by rw [slot_get (hi x)])

include hf C W

theorem iterate (input : Fits r u) (N : Num r u n) (K : Num r u k)
    (J : Num r u j) (L : Data r u (fun _ => code) l) (Q : Computes r u (fun x => encode point (q x)))
    (cap : ∀ x, Ready (l x) (k x)) :
    Iterate r u q (fun x => (l x).length) (fun _ => 3)
      (fun x => row A (n x) (k x) rule₀ (j x) (l x)) (fun _ => encode point) where
  count := count input L
  width := K
  period := number input 3
  seed := Q
  space := by
    have init := size input (HonestImplementationBits.len input Q)
    have charge := (size input (count input L)).mul (size input (cost_code A input N K))
    refine ⟨_,init.add charge,?_⟩
    intro x i h hi _
    exact SourceJobSpace.limit (q x) 3 (row A (n x) (k x) rule₀ (j x) (l x)) _ _
      (growth A (n x) (k x) rule₀ (PublicTheorem.protocol I.wire f) (j x) (l x) (cap x))
      i hi.le (h.take (i*3))
  step a i y H hi B S := by
    obtain ⟨P,D⟩ := slot_code (l := fun x => l (a x)) H.fit (H.get L) B hi
    have O := plus H.fit (H.get J) (times H.fit (number H.fit 2) B)
    exact SourceJobStep.fresh hf C W A (q := y) H.fit (H.get N) (H.get K) O P D S

theorem execute_serves (input : Fits r u) (N : Num r u n) (K : Num r u k)
    (J : Num r u j) (Z : Num r u z) (L : Data r u (fun _ => code) l)
    (Q : Computes r u (fun x => encode point (q x))) (cap : ∀ x, Ready (l x) (k x)) :
    Serves r u (fun x => execute A (n x) (k x) rule₀ (j x) (z x) (l x) (q x))
      (fun x => (l x).length*3+1) (fun _ => save) := by
  have B := ResponseSamplerLoop.serves (iterate hf C W A input N K J L Q cap)
  apply thenDo (m := fun _ => 1) (fun x => mask A (n x) (k x) (z x))
    B K (times input (count input L) (number input 3))
  intro Y s v a h H _ _ E
  exact mask_serves A H.fit (H.get N) (H.get K) (H.get Z) E

end
end OwfCommit.ParentCircuit
