import OwfCommit.Arguments.Implementation.Arms
import OwfCommit.Arguments.Initialization.Packet

/-! Selection of the arm on a live suffix packet and the zero-score
experiment on an absent output. -/
namespace OwfCommit.TerminalCircuitChoose

open ClassicalInteraction
open StackProgramCode (Word)
open StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmPair (pack pair pack_len)
open WordAlgorithmScan (project prefixLen wrap)
open WordAlgorithmPredicate (natLt iteWord)
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine)
open VerifierInputList (Commands)
open HonestImplementationBits (len)
open GateStream (rawStep)
open VerifierInputWalk (Steps)
open RoundSchedulePlan (Plan pad pad_read bytes bytes_length)
open ProverInitializationScript (History)
open ProverInitializationTape (Tape)
open GateArithmeticTable (room lift source extended)
open WordAlgorithmSlice (take drop)
open WordAlgorithmTable (Given table)
open WordAlgorithmLoop (Range)
open WordAlgorithmSum (numEq)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2300

open ArgumentReduction GraphInteraction HamiltonianProtocol ProverInstruments
open SharedOpeningProgram (Program)
open SenderMachine (width)
open ProverInitializationRow (Public packRows)
open ProverInitializationPacket (Present present)
open NPStreamSource (Frame)
open TerminalCircuitSuffix (Output)
open TerminalCircuitRow (arm)
open TerminalCircuitUniform (Generated)
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open WordAlgorithmPredicate (Checks)
open ArgumentImplementationFork (relabel)

attribute [local irreducible] ProtocolGrid.schedule
variable {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F}
    {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (A : Program R)
local notation "P" => PublicTheorem.protocol I.wire f

variable {X : Type} {r n m : X → ℕ} {u : X → Word} {g : X → Frame Word}
    (s : ∀ i, Fin (m i)) (o : ∀ i, Output (g i)) (x : X → Bits 2)

include hf C W in
theorem generate (h : Fits r u)
    (pub : Public r u n (fun i => (g i).statement) (fun i => (g i).graph)
      (fun i => (g i).repetition))
    (D : Computes r u (digits fun i => width A.toHardware (n i)))
    (M : Computes r u (digits m)) (S : Computes r u (digits fun i => (s i).val))
    (B : Computes r u (fun i => List.ofFn (x i))) (O : Present r u (fun _ => packRows) o)
    (hit : ∀ i, (edgeOrder (g i).graph.vertices)[(s i).val]? = some (g i).edge) :
    Generated r u (fun i => arm A P (n i) (g i) (s i) (o i) (x i)) := by
  have H : Checks r u (fun i => (o i).isSome = true) := by
    apply (present h O).output
    intro i
    simp
  apply ArgumentImplementationFork.split h H
  · let Y := {i : X // (o i).isSome = true}
    let a := fun i : Y => i.val
    let v := fun i : Y => ((o (a i)).get i.property).1
    let c := fun i : Y => ((o (a i)).get i.property).2
    have eq (i : Y) : o (a i) = some (v i,c i) := (Option.some_get i.property).symm
    have U : Computes (r ∘ a) (u ∘ a) (fun i => GraphWire.frame (packRows (v i)) ++ c i) := by
      apply (O.restrict a).output
      intro i
      rw [eq i]
      rfl
    obtain ⟨T,K⟩ := project (h.restrict a) U
    apply relabel (ArgumentImplementationArms.choose A hf C W
      (s := fun i => s (a i)) (e := fun i => (g (a i)).edge) (t := v) (coin := fun i => x (a i))
      (h.restrict a) (pub.restrict a) (D.restrict a) T K (M.restrict a)
      (S.restrict a) (B.restrict a) (fun i => hit (a i)))
    intro i
    dsimp only [arm]
    rw [show o i.val = _ from eq i]
    rfl
  · let a := fun i : {i : X // ¬ (o i).isSome = true} => i.val
    apply relabel (ArgumentImplementationArms.dead (h.restrict a) (D.restrict a))
    intro i
    have eq : o i.val = none := by
      have v := i.property
      cases E : o i.val with
      | none => rfl
      | some v' => rw [E] at v; contradiction
    dsimp only [arm]
    rw [eq]
    rfl

end
end OwfCommit.TerminalCircuitChoose
