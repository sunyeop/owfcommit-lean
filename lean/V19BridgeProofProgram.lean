import V19BridgeProofTransfer
import V19BridgeProofTable

/-! Specialize the gate and observer compiler to every reachable terminal request of the actual external protocol. -/
namespace OwfCommit.V19BridgeProofProgram

open ClassicalInteraction NativeSenderOpening
open V19StackProofCode (Word)
open V19NPRowCodec (encodeNat encodeTranscript)
open V19SharedOpeningProgram (Hardware adaptive adaptivePhysical guarded sourcePhysical SourceWord)
open V19SharedOpening (report observe decodeReport)
open V19UniformSender (memory width initialized initializeSource)
open V19BridgeProofFields V19BridgeProofQuery
open V19OpeningLiveSend (graphQuery encode)
open V19RoutineProofTotal (output)
open V19BridgeProofObserve (request native op answer)
open V19BridgeProofDispatch (Outside)
open V19BridgeProofInstall (Installed Call Readback)
open V19GateOpening (Read Send inputBlank)
open V19FiniteGateSet (gates)
open V19UniformSender (Query)
open V19SharedOpeningProgram (guarded_false)
open ProverInstruments (State Action)
noncomputable section
open ArgumentReduction
open V19SharedOpeningProgram (Program uniformFamily uniformGenerators uniformGenerator_polynomial)
open V19BridgeProofEmission (reserve Compiled)
open V19BridgeProofPad (extend)
open V19BridgeProofPhysical (circuit action select)
open V19BridgeProofOutside (terminal)
open V19OpeningRequestBudget (queryLimit reached_request)
open scoped Classical
open Filter
open V19BridgeProofCode (Boot Last)
open V19BridgeProofJobs (WritesBoot WritesLast gateBytes)
open V19BridgeProofTransfer (Ends)
open V19BridgeProofGap (Start)
open V19OpeningProofHardware (Bounded)
open V19RoutineProofCalc (Fits)
open V19RoutineProofGrowth (Poly)
open HonestArgumentCost (Polynomial)
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2200

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (D : WitnessPreservingReduction K R) (key : V19Grid.KeyWire F) (f : FunctionFamily d)
  (A : Program R)
local notation "wire" => V19PublicTheorem.protocol key f
local notation "live" => V19UniformPublicStop.live key f wire
local notation "ref" => fun n => V19OpeningMachineSender.circuit A n D key f
local notation "L" => queryLimit D key f A
local notation "p" => width A.toHardware

/-- The last controller is only run on these public inputs. Hidden state
and reachability are indices of its correctness proof and never machine data. -/
structure EndInput where
  n : ℕ
  x : Position ((ref) n) wire n
  hit : Reached ((ref) n) wire n (live n) ((wire).rounds n) x

local notation "E" => EndInput D key f A
local notation "N" => (fun e : E => e.n)
local notation "T" => (fun e : E => e.x.transcript)
local notation "C" => (fun e : E => (e.x.control : Word))

theorem input_fits (size : Poly id L) : Fits N (gateBytes N T C) := by
  apply (size.restrict N).mono
  intro e
  have h := reached_request D key f A e.n e.x e.hit le_rfl
  have q := (V19BridgeProofOutside.sizes e.n ((wire).rounds e.n) e.x.transcript e.x.control).2.2.1.trans h
  change _ ≤ L e.n
  apply le_trans _ q
  change (V19BridgeProofCode.payload e.n e.x.transcript e.x.control).length ≤
    (true::false::V19BridgeProofCode.payload e.n e.x.transcript e.x.control).length
  simp
  omega

variable (k : ℕ → ℕ)

def Initial (b : ∀ n, Boot (p n + k n)) : Prop :=
  ∀ᶠ n in atTop, (b n).run =
    ((((ref) n).send 0 [] []).run ((ref) n).initial).map
      (Option.map fun (m,c,σ) => (m,c,extend (p n) (k n) σ))

def Terminal (z : ∀ e : E, Last (p e.n + k e.n)) (loss t : ℕ) : Prop :=
  ∀ᶠ n in atTop, ∀ (e : E), e.n = n →
    inversePower n loss * (localTest ((ref) e.n) wire e.n e.x).signedGap wire e.n ≤
      ((z e).test e.x.transcript (extend (p e.n) (k e.n) e.x.state)).signedGap wire e.n +
        inversePower n (loss+t+1)

def Receives (z : ∀ e : E, Last (p e.n + k e.n)) : Prop := WritesLast N T C z

private theorem bounded (B : Hardware) : ∃ cap, Bounded cap B := by
  refine ⟨B.gates.program.extraStacks+B.gates.program.extraLabels+B.gates.coefficient+B.gates.degree+
    B.observer.program.extraStacks+B.observer.program.extraLabels+B.observer.coefficient+B.observer.degree,?_⟩
  unfold Bounded V19OpeningProofTransfer.Fits
  omega

/-- The seven independent routines compile to a fixed hardware pair. The
remaining live calls are handled automatically by the graph controller. -/
theorem shared (size : Poly id L) (b : ∀ n, Boot (p n + k n)) (z : ∀ e : E, Last (p e.n + k e.n))
    (wb : WritesBoot id b) (wz : Receives D key f A k z)
    (first : Initial D key f A k b) {loss t : ℕ} (last : Terminal D key f A k z loss t) :
    ∃ cap, ∀ᶠ n in atTop, ∃ B : Hardware, Bounded cap B ∧
      ∃ s : Start D key f A n B, s.Check D key f A n (inversePower n loss) (inversePower n (loss+t+1)) := by
  obtain ⟨B,g,h⟩ := V19BridgeProofTable.controller wb wz (input_fits D key f A size)
  obtain ⟨cap,small⟩ := bounded B
  refine ⟨cap,?_⟩
  filter_upwards [first,last] with n src dst
  let s : Start D key f A n B :=
    ⟨k n,(b n).seed.word,(g n).allocate,(g n).run.trans src⟩
  refine ⟨B,small,s,?_⟩
  intro x reached
  let e : E := ⟨n,x,reached⟩
  have eq : s.last D key f A n x = (z e).test x.transcript (extend (p n) (k n) x.state) :=
    (h e).run (extend (p n) (k n) x.state)
  rw [eq]
  exact dst e rfl

end
end OwfCommit.V19BridgeProofProgram
