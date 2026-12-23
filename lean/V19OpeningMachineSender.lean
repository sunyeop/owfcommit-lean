import V19OpeningMachine
import V19OpeningMachineFrame
import V19OpeningCoinSender

/-! Install the saved opening controller in the graph reduction's sender.
The only control passed between external calls is the serialized frame. -/
namespace OwfCommit.V19OpeningMachineSender

open ClassicalInteraction ArgumentReduction ProverInstruments NativeSenderOpening Filter
open V19OpeningLiveSend
open V19NPStreamSource (Frame)
open V19HeavyParentInstrument (Program)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

def pack (n d : ℕ) (f : Option (Frame Message)) : Message :=
  f.elim [] (encode n d)

@[simp] theorem parse_pack (n d : ℕ) (f : Option (Frame Message)) :
    parse n d (pack n d f) = f := by
  cases f with
  | none => rfl
  | some frame => exact parse_encode n d frame

private theorem pack_live (n d : ℕ) (f : Frame Message) : pack n d (some f) ≠ [] := by
  simp [pack,encode,graphQuery,V19SharedOpeningProgram.Query.encode]

noncomputable section

variable {R : Relation} (A : V19SharedOpeningProgram.Program R) (P : BitProtocol) (n d : ℕ)

private def call (j : ℕ) (t : Transcript) (control : Message) : Action Message d :=
  V19OpeningMachine.dispatch A n d (V19OpeningMachineFrame.sendBytes n j t control)

private theorem call_run (j : ℕ) (t : Transcript) (frame : Frame Message) (ρ : State d) :
    (call A n d j t (encode n d frame)).run ρ =
      ((V19NPStreamControl.send (V19SharedOpeningProgram.uniformFamily R) A P n j t frame).run ρ).map
        (Option.map fun (m,next,σ) => (m,encode n d next,σ)) := by
  rw [call,V19OpeningMachineFrame.sendBytes_eq,V19OpeningMachine.dispatch_run,V19OpeningMachine.run_eq,
    V19OpeningLiveSend.execute_send A n d P]

variable (boot : Program (Option (Frame Message)) d)

/-- Boot executes only on the initial control word. A live send uses its
loaded continuation directly and carries forward its serialized report. -/
def send (j : ℕ) (t : Transcript) (control : Message) : Action Message d :=
  if control = [] then
    V19NPStreamSender.asAction (V19NPStreamRounds.bindLive boot fun f =>
      Program.send (call A n d j t (encode n d f)))
  else call A n d j t control

open private OwfCommit.V19NPStreamSender.tagged from V19NPStreamSender

private def recode : Option (Message × Option (Frame Message) × State d) →
    Option (Message × Message × State d) := Option.map fun (m,c,σ) => (m,pack n d c,σ)

private theorem recode_tagged (o : Option (Message × Frame Message × State d)) :
    recode n d (OwfCommit.V19NPStreamSender.tagged o) =
      o.map (fun (m,f,σ) => (m,encode n d f,σ)) := by cases o <;> rfl

theorem send_run (initial ρ : State d) (j : ℕ) (t : Transcript) (f : Option (Frame Message)) :
    (send A n d boot j t (pack n d f)).run ρ =
      (((V19NPStreamSender.circuit boot initial
        (V19NPStreamControl.send (V19SharedOpeningProgram.uniformFamily R) A P n)).send j t f).run ρ).map
        (recode n d) := by
  cases f with
  | none =>
    rw [show pack n d none = [] from rfl,send,ite_eq_left rfl,V19NPStreamSender.asAction_run,
      V19NPStreamRounds.bindLive,Program.run_continueWith,PMF.map_bind]
    rw [show (((V19NPStreamSender.circuit boot initial
        (V19NPStreamControl.send (V19SharedOpeningProgram.uniformFamily R) A P n)).send j t none).run ρ) =
        (((V19NPStreamSender.circuit boot ρ
          (V19NPStreamControl.send (V19SharedOpeningProgram.uniformFamily R) A P n)).send j t none).run ρ) from rfl,
      V19NPStreamSender.firstSend,PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext ⟨o,σ⟩
    cases o with
    | none => simp [PMF.pure_map,V19NPStreamRounds.read,recode]
    | some f =>
      simp only [Option.elim_some]
      have measured : ((Program.send (call A n d j t (encode n d f))).run σ).map
          (V19NPStreamRounds.read V19NPStreamRounds.pair) =
          (call A n d j t (encode n d f)).run σ := Program.run_send _ _
      rw [measured,call_run A P,PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun o => (recode_tagged n d o).symm)
  | some f =>
    rw [send,ite_eq_right (pack_live n d f),V19NPStreamSender.laterSend,PMF.map_comp]
    change (call A n d j t (encode n d f)).run ρ = _
    rw [call_run A P]
    exact congrArg (PMF.map · _) (funext fun o => (recode_tagged n d o).symm)

section Concrete

open V19SharedOpeningProgram

variable {K : ReductionModel} {k : ℕ → ℕ} {F : NativeTargetHash.Family}
  (D : WitnessPreservingReduction K R) (key : V19Grid.KeyWire F) (f : FunctionFamily k)

local notation "wire" => V19PublicTheorem.protocol key f
local notation "source" => V19OpeningCoinSender.circuit D key f A n
local notation "mem" => (uniformGenerators A n).memory
local notation "prefix" => V19OpeningCoinExecution.source (uniformFamily R) D A wire n
  uniformGenerators uniformGenerator_polynomial
local notation "live" => V19UniformPublicStop.live key f wire n

/-- Use the saved controller on the external wire. The original measured
opening channel receives the recovered graph frame at the end. -/
def circuit : Circuit where
  memory := mem
  output := (source).output
  Control := Message
  control := []
  initial := (source).initial
  send := send A n mem prefix
  prepare t c := (source).prepare t (parse n mem c)
  distinguish t c := (source).distinguish t (parse n mem c)
  bit t c := (source).bit t (parse n mem c)
  witness t c := (source).witness t (parse n mem c)

def transport : V19OpeningReached.Transport source (circuit A n D key f) wire n live where
  control := pack n mem
  state := id
  initial := rfl
  start := rfl
  send j p _ := send_run A wire n mem prefix (source).initial p.state j p.transcript p.control

theorem score (b : Bool) :
    V19OpeningAdvantage.score key f (circuit A n D key f) n b =
      V19OpeningAdvantage.score key f source n b := by
  apply (transport A n D key f).score_of_terminal b
  intro p _
  simp only [NativeSenderOpening.localTest,V19OpeningReached.Transport.position,transport,circuit,parse_pack,id]

theorem gap : (test (circuit A n D key f) wire n live).signedGap wire n =
    V19NPStreamReduction.expectedGap D (uniformFamily R) uniformGenerators uniformGenerator_polynomial key f A n := by
  calc
    _ = (test source wire n live).signedGap wire n := by
      change V19OpeningAdvantage.score key f _ n false - V19OpeningAdvantage.score key f _ n true =
        V19OpeningAdvantage.score key f _ n false - V19OpeningAdvantage.score key f _ n true
      rw [score A n D key f false,score A n D key f true]
    _ = _ := V19OpeningCoinSender.gap D key f A n

/-- One program at each fixed precision matches the two one-sided
acceptance bounds for the sender with serialized live controls. -/
def Compiles (J : Interpreter) : Prop := ∀ (B : V19SharedOpeningProgram.Program R) t,
    ∃ u : J.Program, ∀ᶠ m in atTop,
      V19OpeningAdvantage.score key f (circuit B m D key f) m false ≤
        V19OpeningAdvantage.score key f (J.circuit wire u m) m false + inversePower m t ∧
      V19OpeningAdvantage.score key f (J.circuit wire u m) m true ≤
        V19OpeningAdvantage.score key f (circuit B m D key f) m true + inversePower m t

theorem compiles_iff (J : Interpreter) : Compiles D key f J ↔ V19OpeningCoinSender.Compiles D key f J := by
  simp only [Compiles,V19OpeningCoinSender.Compiles,score]

end Concrete
end
end OwfCommit.V19OpeningMachineSender
