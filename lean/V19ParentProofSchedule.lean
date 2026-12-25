import V19ParentProofPlan
import V19JobProofSchedule

/-! Generate precisely the ordered parent portion of the public tree
traversal. The serialized list also bounds every sampled row's width. -/
namespace OwfCommit.V19ParentProof

open ClassicalInteraction
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin
open V19RoutineProofMul (times)
open V19RoutineProofRelease (literal)
open V19RoutineProofHistory (History)
open V19RoutineProofTrace (record)
open V19CircuitProofPacket (cat)
open V19RoutineProofScan (wrap project)
open V19RoutineProofSequence (Data serial)
open V19HonestProofLayout (code)
open V19ResponderProofData (Access Serves)
open V19ResponderProofOption (encode byCode failed)
open V19TailProofCode (point sent)
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19UniformSender (Program)
open V19ResponderProofCompose (thenDo transform)
open V19TargetProofSchedule (Num)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

open V19HonestProofPlan (plan)
open V19HonestProofOrder (parents parent_eq)
open V19HonestProofTraverse (Emit Traversal)
open V19RoutineProofSequence (count)
open V19RoutineProofSum (numEq)
open V19HonestProofPrograms (build)
attribute [local irreducible] V19Grid.schedule

section
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (A : Program) (I : Index F)
    (f : FunctionFamily d) (n : ℕ) (normal : (V19Grid.schedule I.wire f).normal n = true)
    (i : Fin ((V19Grid.schedule I.wire f).copies.count n))

def schedule := plan (V19ParentJobCoins.jobs I.wire f n normal i)
def ticks := (schedule I f n normal i).length*3+1
def room := A.gates.fuel n + (serial code (schedule I f n normal i)).length

theorem room_bound (k : ℕ) (cap : room A I f n normal i ≤ k) :
    A.gates.fuel n ≤ k ∧ Ready (schedule I f n normal i) k :=
  ⟨(Nat.le_add_right _ _).trans cap,ready _ _ ((Nat.le_add_left _ _).trans cap)⟩
end

variable {X : Type} {r n : X → ℕ} {u : X → Word}

theorem traversal {S : X → NativeHonestTree.Shape}
    (input : Fits r u) (D : Traversal r u S) :
    Data r u (fun _ => code) (fun x => plan (NativeTape.Reader.firstParents (S x))) := by
  apply V19HonestProofLayout.build (l := fun x => NativeTape.Reader.firstParents (S x)) input
  intro b
  have E : Emit r u (fun _ => parents (V19HonestProofLayout.program b)) := by
    intro Y p v a P Q h U _ V _ leaf
    cases leaf
    · exact V19HonestProofLayout.node h b V
    · exact literal h []
  exact (D.run input E true).output fun _ => parent_eq _ _

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (C : Code I) (W : WidthCode d) (A : Program)
    {normal : ∀ x, (V19Grid.schedule I.wire f).normal (n x) = true}
    {i : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x))}

local notation "S" => V19Grid.schedule I.wire f
local notation "rows₀" => (fun x => schedule I f (n x) (normal x) (i x))
include C W

theorem schedule_data (input : Fits r u) (N : Num r u n) (J : Num r u (fun x => (i x).val)) :
    Data r u (fun _ => code) rows₀ := by
  have cal := build f C W input N
  have pos := V19HonestProofSlots.position (S).copies (j := i) input cal.repetitions J
  let ok := fun x => (V19Grid.normal_iff I.wire f (n x)).mp (normal x)
  have G := V19HonestProofTraverse.scheduled (f := f) C W input N ok
    (i := fun x => ((S).copies.pair (n x) (i x)).1) pos
  exact traversal input G

theorem sizes (input : Fits r u) (N : Num r u n) (J : Num r u (fun x => (i x).val)) :
    Num r u (fun x => room A I f (n x) (normal x) (i x)) ∧
    Num r u (fun x => ticks I f (n x) (normal x) (i x)) := by
  have L := schedule_data C W (f := f) (normal := normal) (i := i) input N J
  exact ⟨plus input (V19SendProofUniform.sizes A input N).2.1 (V19HonestProofBits.len input L),
    plus input (times input (count input L) (number input 3)) (number input 1)⟩

theorem clocks (input : Fits r u) (N : Num r u n) (J : Num r u (fun x => (i x).val)) :
    Num r u (fun x => V19FreshParent.sourceCut I.wire f (n x) (normal x) (i x)) ∧
    Num r u (fun x => V19PreKeyExecution.boundary S (n x) (i x)) := by
  have cal := build f C W input N
  have start := times input J cal.span
  have m := V19TagProof.pivots_code input N (V19RoutineProofWidth.invoke W input N)
  have num := V19JobProofEndpoint.sites C W f input N
  have L := times input num (times input (number input 2) m)
  have rounds : Num r u (fun x => V19SourceClock.sourceRounds I.wire f (n x) (normal x) (i x)) :=
    numEq L (fun x => (V19SourceClock.sourceRounds_eq I.wire f (n x) (normal x) (i x)).symm)
  exact ⟨plus input start rounds,plus input start cal.first⟩

end
end OwfCommit.V19ParentProof
