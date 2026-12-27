import OwfCommit.Circuits.Frontier.Log
import OwfCommit.Circuits.Security.Resources

/-!
# Worst-case resource bounds for the external interpreter

The charged request paths are lifted through the equality of interfaces
and the equality of the actual round instruments. In particular, no
passage from a channel equality to a claim about its implementation cost
is used here. Clock and physical-address charges are those of the
constructed fixed array including its unused sites.
-/
namespace OwfCommit.FrontierCircuit.Device

open ArgumentReduction RelationExecution
open CircuitModel (Network NandProver)
open CircuitModel
open CircuitInteractionCost
open CircuitSelector (Tables Source)
open WordAlgorithmGrowth (Poly)
open SharedOpeningProgram (Hardware)
open SZKApproximateRepeats (RoundFamily)
open InputSizedVerifier (native)
open CircuitVerifierCost (Path Event cost calls)
open ProtocolConstructionEndpoint (protocol)
open LengthNormalization (Secure)
open UniformDirectedCompiler (Compiler)
open WordAlgorithmSlice (joinWords)
open StackProgramUnary (ones)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000
set_option maxRecDepth 2900

def Layouts (B : Network) (T : Tables) : Prop :=
  UniformTuringMachine.Polynomial id ones (fun n =>
    joinWords (Tables.layout (Source.network B) T.boot T.call n)
      ((UniformTuringMachine.PortLayout.data B.reader).description n))

theorem layouts {B : Network} {T : Tables} (h : T.Implements (Source.network B)) :
    Layouts B T :=
  (UniformTuringMachine.unary_iff _).mpr
    ((CircuitTMReverse.unary_generator h.generated).join
      (CircuitTMReverse.ArrayNetwork.ofNetwork B).reader.uniform)

variable {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f)

def SenderCost (P : BitProtocol) (A : Device) : Prop :=
  let B := A.network
  ∃ (T : Tables) (H : T.Implements (Source.network B)) (budget : ℕ → ℕ),
    H.replace B.denote = A.denote ∧ Layouts B T ∧ Poly id budget ∧
    ∀ n live, (Bit.trace B P n live).law.map
          (fun z => z.1.map (BitPrefix.retain (B.denote.sender n) P n)) =
        BitPrefix.law (A.denote.sender n) P n live ∧
      ∀ z, z ∈ (Bit.trace B P n live).law.support →
        z.2.length ≤ P.rounds n + 4 ∧ work B T n z.2 ≤ budget n

theorem sender_cost (A : Device) : SenderCost (protocol hf) A := by
  obtain ⟨T,H,b,e,p,h⟩ := Bit.constructed A.network hf
  refine ⟨T,H,b,e.trans A.network_eq,layouts H,p,fun n live => ⟨?_,h n live⟩⟩
  exact (Bit.retained A.network (protocol hf) n live).trans
    (by rw [A.network_eq])

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)

theorem FalseProver.represented (A : FalseProver R) :
    ∃ N : NandProver R, N.network = A.device.network ∧ N.strategy = A.strategy := by
  obtain ⟨B,h⟩ := A
  have e : ∃ k : B.network.denote.FalseOnly R,
      B.network.denote.strategy k = B.denote.strategy h := by
    rw [B.network_eq]
    exact ⟨h,rfl⟩
  obtain ⟨k,a⟩ := e
  exact ⟨⟨B.network,k⟩,rfl,a⟩

def ProverCost (P : BitProtocol) (A : FalseProver R) : Prop :=
  ∃ (N : NandProver R) (T : Tables) (H : T.Implements (Source.network N.network)),
    N.strategy = A.strategy ∧ H.replace N.network.denote = A.device.denote ∧
    Layouts N.network T ∧ Graph.Efficient N D P T ∧
    ∀ n, (Graph.trace N D P n).law.map (fun z => z.1.2) =
      (runs R).experiment D P A n

theorem prover_cost (A : FalseProver R) : ProverCost D (protocol hf) A := by
  obtain ⟨N,eq,strategy⟩ := A.represented
  obtain ⟨T,H,e,fast⟩ := Graph.constructed N D hf
  refine ⟨N,T,H,strategy,e.trans ?_,layouts H,fast,fun n => ?_⟩
  · rw [eq,A.device.network_eq]
  · rw [fast.correct,NandProver.runs_eq,runs_eq,strategy]

variable (P : BitProtocol) (A : Device) (S : RoundFamily native) (q : Device → Hardware)

/-- Equality of instruments includes rank and every Kraus matrix. -/
theorem real_eq (s : Network → Hardware) :
    (views D S q).real A = (Network.views D S s).real A.network := by
  have step : (schedule S q).real A = (Network.schedule S s).real A.network := by
    funext P n h g C d i
    exact actual P A.network_eq.symm n h g C d i
  funext P n x w d
  simp only [views,Network.views,CompiledViews.model,SequentialVerifier.Schedule.model,step]

def repeated (n : ℕ) (x : Message) (d : ℕ) (ws : List Message) :=
  SequentialVerifier.sequence (ws.map fun w => (views D S q).real A P n x w d)

theorem repeated_eq (s : Network → Hardware) (n : ℕ) (x : Message) (d : ℕ) (ws : List Message) :
    repeated D P A S q n x d ws =
      CircuitVerifierCost.repeated D A.network P S s n x d ws := by
  unfold repeated CircuitVerifierCost.repeated
  rw [real_eq D A S q s]

def VerifierCost (C : Compiler R) (P : BitProtocol) (A : Device) : Prop :=
  let B := A.network
  ∃ (T : Tables) (H : T.Implements (Source.network B)) (c k : ℕ),
    H.replace B.denote = A.denote ∧ Layouts B T ∧
      ∀ (S : RoundFamily native) (q : Device → Hardware) (n : ℕ) (x : Message)
        (d : ℕ) (ws : List Message) j, ∃ l,
        Path B ((repeated C.toBinary.toReduction P A S q n x d ws).kraus () j) l ∧
        l.length ≤ ws.length * (calls P n (C.toBinary.toReduction.target n x).vertices + 1) ∧
        (l.map (Event.arrayCost B T)).sum ≤ cost B T l ∧
        ws.length * (C.toBinary.statementTime n x +
          DirectedHamiltonian.graphClock (C.toBinary.statement n x)) + cost B T l ≤
          ws.length * (c * (n + x.length + Nat.clog 2 d + 1)^k)

theorem verifier_cost (C : Compiler R) : VerifierCost C (protocol hf) A := by
  obtain ⟨T,H,c,k,e,h⟩ := CircuitVerifierCost.worst_case hf C A.network
  refine ⟨T,H,c,k,e.trans A.network_eq,layouts H,?_⟩
  intro S q n x d ws
  rw [repeated_eq _ _ _ _ _ (fun _ => q A)]
  exact h S (fun _ => q A) n x d ws

end
end OwfCommit.FrontierCircuit.Device
