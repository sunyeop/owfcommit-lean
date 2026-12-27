import OwfCommit.Recording.Controller.Data

/-!
# Source and root operations of the recorder

A bounded transcript, control word and copy index determine the source query. Conversion
between seed bits and basis indices preserves the seed used by the trial. The resulting
controller combines source estimation and trials with root estimation and repair.
-/
namespace OwfCommit.RecorderControllerData

open ClassicalInteraction Matrix
open PublicHashKey (Index)
open UniformCollisionRegistration (Request)
open SenderMachine (interpreter width)
open ResponseSamplerFlow (size message)
open ResponseSamplerRoutines (Domain source precision memory embedding)
open TargetReductionSchedule (Num)
open TargetReductionRequest (cutoff normal)
open RecorderControllerRequest (Query Slot Packed LocalInput)
open RecorderControllerDomain (copies Bounds)
open RecorderControllerProgram (Generates Allocation)
open RecorderControllerGuard (Cells Short Laws ShortUniform)
open RecorderControllerSetup (installed)
open TargetReductionSourceKit (Board Enquiry Verifies)
open WordAlgorithmTrace (record)
open StackProgramCode (Word)
open AdaptiveTrial (Tagged)
open TrialSubspace.Bank (Factors)
open TerminalLiftSource (bank)
open HeavySourceEstimate.Native (sourceGuessEffect)
open RecorderControllerNative (trial)
open ResponseSamplerLabel (code read)
open FiniteGateSet (basis)
open UniformEstimateCutoff (pairs)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule FiniteGateCompiler.precision

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
    (I : Index F) (f : FunctionFamily d) (q : ℕ+) (a : Request interpreter)
    {N : ℕ} (large : cutoff I f ≤ N) (L : Domain I N → ℕ)

local notation "M₀" => Domain I N
local notation "G₀" => source I f a large
local notation "b₀" => precision (d := d) I q a


local notation "Y₀" => pre I f L
local notation "Z₀" => act I f q a large L
local notation "D₀" => devices I f q a large L
local notation "s₀" => seed I q a d
local notation "m₀" => m I f q a large
local notation "w₀" => padded I f q a large
local notation "p₀" => (fun x => width a.sender (size x))


open RecorderControllerRoot (Family)
open TargetReductionSourceKit (operation)
open TrialSubspace (duration)

abbrev limit (x : M₀) := 3*(L x+1)

abbrev ready (j g k : M₀ → ℕ) :=
  Family G₀ (fun _ => id) (limit I L)
    (fun x => embedding I f a large x (j x) (g x))
    size message b₀ k (fun x => 12*(pairs (m₀ x)+1)+7)

def query (x : M₀) (t : Short record (L x)) (u : Short (id : Word → Word) (L x))
    (i : Fin (copies I f x)) : Y₀ :=
  ⟨x,t,⟨[],Nat.zero_le _⟩,u,i⟩

def action (x : M₀) (t : Short record (L x)) (u : Short (id : Word → Word) (L x))
    (i : Fin (copies I f x)) (y : Fin (2*(pairs (m₀ x)+1)+1))
    (z : Fin (w₀ x)) (g : Fin (2^s₀ x)) : Z₀ :=
  ⟨query I f L x t u i,y,z,(basis _).symm g⟩

theorem readSeed (x : M₀) (t : Short record (L x)) (u : Short (id : Word → Word) (L x))
    (i : Fin (copies I f x)) (y : Fin (2*(pairs (m₀ x)+1)+1))
    (z : Fin (w₀ x)) (g : Fin (2^s₀ x)) :
    useSeed I f q a large L (action I f q a large L x t u i y z g) = g :=
  (basis (s₀ x)).apply_symm_apply g

variable {j g k : Domain I N → ℕ} (B : Bundle I f q a large L)
    (fit : Allocation B.instruments j g k) (R : ready I f q a large L j g k)

def stages (x : M₀) :
    Cells (G₀ x) (b₀ x) id (L x) (memory I a x (j x) (g x)) (k x)
      (12*(pairs (m₀ x)+1)+7) (duration (m₀ x)) where
  estimate t u i := (fit.space (query I f L x t u i)).run (pairs (m₀ x))
  operation t u i y z w := operation fit (action I f q a large L x t u i y z w)
  root t w u i := R.estimate x t.val w.val u.val i
  repair t w u i := R.repair x t.val w.val u.val i

end
end OwfCommit.RecorderControllerData
