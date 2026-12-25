import V19BridgeProofArms
import V19BootProofPacket

/-! Selection of the arm on a live suffix packet and the zero-score
experiment on an absent output. -/
namespace OwfCommit.V19LastProofChoose

open ClassicalInteraction
open V19StackProofCode (Word)
open V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofMul
open V19RoutineProofFlush (fits_of_computes)
open V19RoutineProofPair (pack pair pack_len)
open V19RoutineProofScan (project prefixLen wrap)
open V19RoutineProofPredicate (natLt iteWord)
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine)
open V19DecodeProofList (Commands)
open V19HonestProofBits (len)
open V19GateStream (rawStep)
open V19DecodeProofWalk (Steps)
open V19ScheduleProofPlan (Plan pad pad_read bytes bytes_length)
open V19BootProofScript (History)
open V19BootProofTape (Tape)
open V19CircuitProofTable (room lift source extended)
open V19RoutineProofSlice (take drop)
open V19RoutineProofTable (Given table)
open V19RoutineProofLoop (Range)
open V19RoutineProofSum (numEq)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2300

open ArgumentReduction GraphInteraction HamiltonianProtocol ProverInstruments
open V19SharedOpeningProgram (Program)
open V19UniformSender (width)
open V19BootProofRow (Public packRows)
open V19BootProofPacket (Present present)
open V19NPStreamSource (Frame)
open V19LastProofSuffix (Output)
open V19LastProofRow (arm)
open V19LastProofUniform (Generated)
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19RoutineProofPredicate (Checks)
open V19BridgeProofFork (relabel)

attribute [local irreducible] V19Grid.schedule
variable {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F}
    {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (A : Program R)
local notation "P" => V19PublicTheorem.protocol I.wire f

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
  apply V19BridgeProofFork.split h H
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
    apply relabel (V19BridgeProofArms.choose A hf C W
      (s := fun i => s (a i)) (e := fun i => (g (a i)).edge) (t := v) (coin := fun i => x (a i))
      (h.restrict a) (pub.restrict a) (D.restrict a) T K (M.restrict a)
      (S.restrict a) (B.restrict a) (fun i => hit (a i)))
    intro i
    dsimp only [arm]
    rw [show o i.val = _ from eq i]
    rfl
  · let a := fun i : {i : X // ¬ (o i).isSome = true} => i.val
    apply relabel (V19BridgeProofArms.dead (h.restrict a) (D.restrict a))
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
end OwfCommit.V19LastProofChoose
