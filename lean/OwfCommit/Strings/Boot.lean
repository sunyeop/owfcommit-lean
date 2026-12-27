import OwfCommit.Arguments.Initialization.Endpoint

/-! A single classical controller generates the initial block and decodes
its reply for a family of scripts with arbitrary uniform widths and clocks. -/
namespace OwfCommit.StringBoot

open StackProgramCode (Word)
open GateStream (unary)
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmJoin (digits number)
open WordAlgorithmRelease (literal)
open UniformWordMachine (Machine)
open ProverInitializationScript (Script History)
open ProverInitializationSend (Reply)
open ProverInitializationTape (Tape)
open ProverInitializationRepeat (Info)
open ProverInitializationLaunch (write)
open ProverInitializationPanel (Shape setup Sized)
open ProverInitializationController (Callable controller)
open ProverInitializationMachine (count readTime encodeHeader)
open ArgumentImplementationCode (Boot)
open ArgumentImplementationJobs (WritesBoot unary_room)
open CoherentSimulationStage (ComputesPlan)
open RoundSchedulePlan (Plan)
open SharedOpening (blankState)
open NPStreamRounds (pair)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false

variable (p e t : ℕ → ℕ) (S : ∀ i, Script (2^p i) (e i) Reply)

/-- All histories have a uniformly readable command and reply. -/
abbrev Uniform : Prop :=
  ∀ {X : Type} {r : X → ℕ} {u : X → Word} (n : X → ℕ) (h : ∀ i, History (e (n i))),
    Fits r u → Computes r u (digits n) → Tape r u h →
      Info r u (fun _ => write) (fun i => S (n i)) h

def shape : Shape ℕ where
  n := id
  u := unary
  p := p
  k := e
  t := t
  c := fun _ => 0

def plans (i : ℕ) : Bits 0 → Plan (2^p i) (e i) :=
  fun _ => (S i).plan

variable (P : Computes id unary (digits p)) (E : Computes id unary (digits e))
    (T : Computes id unary (digits t)) (valid : ∀ i, (S i).Valid) (info : Uniform p e S)

include P E T in
theorem sizes : Sized (shape p e t) :=
  ⟨unary_room id,count,P,E,T,number (unary_room id) 0⟩

include info in
theorem control : Callable (shape p e t) (plans p e S) := by
  intro X n r u _ h fit _ U _ H _
  have N := readTime (n := n) fit U
  exact ⟨(info n h fit N H).gates,literal fit [false]⟩

include P E T info in
theorem machine :
    ∃ M : Machine, ∀ i, ComputesPlan (setup (shape p e t) i) M (plans p e S i) :=
  controller (shape p e t) (plans p e S) (sizes p e t P E T) (control p e t S info)

def program (M : Machine) (i : ℕ) : Boot (p i) :=
  ProverInitializationLaw.boot (setup (shape p e t) i) M (S i)

include P E T info in
theorem writes (M : Machine) : WritesBoot id (program p e t S M) := by
  let B := setup (shape p e t)
  have ok := sizes p e t P E T
  have H := encodeHeader ok
  constructor
  · exact ArgumentImplementationZero.source ok.fit ok.width
  · exact ProverInitializationStream.encode B M ok.fit ok.width ok.slot ok.steps ok.coins H
  · obtain ⟨fit,N,F⟩ := ProverInitializationRead.parse B M ok.width ok.slot ok.steps ok.coins H
    exact (info (ProverInitializationRead.time B M) (ProverInitializationRead.recover B M) fit N F).value

include P E T valid info in
/-- One uniformly generated program has the exact joint reply and memory law at every length. -/
theorem begins :
    ∃ b : ∀ n, Boot (p n), WritesBoot id b ∧ ∀ n,
      (b n).run = ((S n).run (t n) (blankState 0)).map (NPStreamRounds.read pair) := by
  obtain ⟨M,ok⟩ := machine p e t S P E T info
  refine ⟨program p e t S M,writes p e t S P E T info M,?_⟩
  intro n
  exact ProverInitializationLaw.run (setup (shape p e t) n) M
    (zero := rfl) (A := S n) (works := ok n) (valid n)

end
end OwfCommit.StringBoot
