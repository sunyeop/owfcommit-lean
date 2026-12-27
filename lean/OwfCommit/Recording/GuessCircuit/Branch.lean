import OwfCommit.Recording.GuessCircuit.Frame
import OwfCommit.Recording.GuessCircuit.Body
import OwfCommit.Extraction.TerminalTable.History

/-! Uniform generation of Boolean branches, reports and controlled continuations. -/
namespace OwfCommit.GuessCircuitBranch

open ClassicalInteraction Matrix CompilerTarget TwoPhaseCommitment
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmSlice
open WordAlgorithmBit WordAlgorithmSub
open WordAlgorithmHistory (History)
open HonestImplementationCases (Bit)
open FairTapeMachine (WidthCode)
open PublicHashKey IndexedWireHash
open SenderMachine (Program width)
open FiniteGateSet (basis)
open scoped Classical
noncomputable section
set_option maxHeartbeats 220000
set_option maxRecDepth 2200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule
open ResponseSamplerOption (encode)
open ResponseSamplerData (Serves Access Slots)
open ResponseSamplerCompose (fixed transform)
open WordAlgorithmScan (project wrap)
open WordAlgorithmTrace (record)
open SenderMachine (interpreter memory)
open GuessCircuitPrefix (Place step span)
open SenderCircuitPlan (send)
open private OwfCommit.ContinuationTrial.destination from OwfCommit.Binding.ContinuationTrial
open GateArithmeticPacket (cat)
open GuessCircuitFrame (place placeData format parse unpack report reportData sent)
open WordAlgorithmRelease
open MeasuredProgramPlan (Plan)
open ResponseSamplerLocal (bind constant)
open ResponseSamplerCompose (thenDo)
open SenderMemoryScript (Row Static first)
open MeasuredProgramLocal (action)
open GuessCircuitBody (Body Built)

variable {X : Type} {r d p k t l : X → ℕ} {u : X → Word}
    {α β : Type} {a : α → Word} {b : β → Word}
    {P : ∀ x, Plan α (d x) (k x)} {Q : ∀ x, Plan β (d x) (k x)}

def bool (x : Bool) : Word := [x]
def unit (_ : Unit) : Word := []

theorem either {P' : ∀ x, Plan α (d x) (k x)} {test : X → Bool}
    (T : Bit r u test) (A : Serves r u P t (fun _ => a)) (B : Serves r u P' t (fun _ => a)) :
    Serves r u (fun x => if test x then P x else P' x) t (fun _ => a) where
  command := by
    intro Y s v f h F H l
    apply (byBit F.fit (F.get T) (A.command f h F H l) (B.command f h F H l)).output
    intro y
    by_cases e : test (f y) = true <;> simp [e]
  output := by
    intro Y s v f h F H l
    apply (byBit F.fit (F.get T) (A.output f h F H l) (B.output f h F H l)).output
    intro y
    by_cases e : test (f y) = true <;> simp [e]

theorem follow (K : Computes r u (digits k)) (T : Computes r u (digits t))
    (A : Serves r u P t (fun _ => a)) (B : Serves r u Q l (fun _ => b)) :
    Serves r u (fun x => bind (P x) (t x) (fun _ => Q x))
      (fun x => t x + l x) (fun _ => b) :=
  thenDo (fun x _ => Q x) A K T (fun _ _ H _ _ _ => B.pull H)

theorem verify {G T : ∀ x, Plan Bool (d x) (k x)}
    (input : Fits r u) (K : Computes r u (digits k))
    (A : Serves r u G (fun _ => 1) (fun _ => bool))
    (B : Serves r u T l (fun _ => bool)) :
    Serves r u (fun x => bind (G x) 1 (fun b => if b then T x else constant false))
      (fun x => 1 + l x) (fun _ => bool) := by
  refine thenDo (fun x b => if b then T x else constant false) A K (number input 1) ?_
  intro Y s v f h H _ _ J
  apply either (test := fun y => (G (f y)).output (h y)) J (B.pull H)
  exact fixed (literal H.fit [false])

theorem invert {G : ∀ x, Plan Bool (d x) (k x)}
    (A : Serves r u G t (fun _ => bool)) :
    Serves r u (fun x => ResponseSamplerLocal.map (G x) (!·)) t (fun _ => bool) := by
  apply transform (fun _ => (!·)) A
  intro Y s v f h H J
  apply (byBit H.fit (a := h) J (literal H.fit [false]) (literal H.fit [true])).output
  intro y
  cases h y <;> rfl

theorem route {G : ∀ x, Plan Bool (d x) (k x)} {test : X → Bool}
    (T : Bit r u test) (A : Serves r u G t (fun _ => bool)) :
    Serves r u (fun x => if test x then ResponseSamplerLocal.map (G x) (!·) else G x)
      t (fun _ => bool) :=
  either T (invert A) A

variable {D : ∀ x, Row (p x)}

theorem detect (K : Computes r u (digits k)) (S : Static r u D) :
    Serves r u (fun x => action (k x) (D x) first) (fun _ => 1) (fun _ => bool) where
  command _ _ H _ _ := H.get S.commands
  output := by
    intro Y s v f h H W L
    have M : ProverInitializationTape.Tape s v h := ⟨H.get K,W.count,W.data⟩
    apply (TerminalTable.flag_code H.fit M (H.get S.env)).output
    intro y
    simp only [TerminalTable.flag,List.take_of_length_le (L y).le]
    rfl

theorem phase (S : Static r u D) :
    Serves r u (fun x => action (k x) (D x) (fun _ => ())) (fun _ => 1) (fun _ => unit) where
  command _ _ H _ _ := H.get S.commands
  output _ _ H _ _ := literal H.fit []

theorem static_pull {Y : Type} {s : Y → ℕ} {v : Y → Word} {q : Y → X}
    (S : Static r u D) (H : Access r u s v q) :
    Static s v (fun y => D (q y)) :=
  ⟨fun y => S.blank (q y),H.get S.env,H.get S.commands⟩

theorem built_pull {Y : Type} {s : Y → ℕ} {v : Y → Word} {q : Y → X}
    {E : ∀ x, Body (p x)} (S : Built r u E) (H : Access r u s v q) :
    Built s v (fun y => E (q y)) :=
  ⟨static_pull S.verified H,static_pull S.phase H,static_pull S.selected H⟩

end
end OwfCommit.GuessCircuitBranch
