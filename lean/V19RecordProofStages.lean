import V19RecordProofData

namespace OwfCommit.V19RecordProofData

open ClassicalInteraction Matrix
open V19PublicKey (Index)
open V19UniformCollisionRegistration (Request)
open V19UniformSender (interpreter width)
open V19ResponderProofFlow (size message)
open V19ResponderProofRoutines (Domain source precision memory embedding)
open V19TargetProofSchedule (Num)
open V19TargetProofRequest (cutoff normal)
open V19RecordProofRequest (Query Slot Packed LocalInput)
open V19RecordProofDomain (copies Bounds)
open V19RecordProofProgram (Generates Allocation)
open V19RecordProofGuard (Cells Short Laws ShortUniform)
open V19RecordProofSetup (installed)
open V19TargetProofSourceKit (Board Enquiry Verifies)
open V19RoutineProofTrace (record)
open V19StackProofCode (Word)
open V19AdaptiveProofTrial (Tagged)
open V19GaugeProof.Bank (Factors)
open V19EndLiftProofSource (bank)
open V19HeavySourceEstimate.Native (sourceGuessEffect)
open V19RecordProofNative (trial)
open V19ResponderProofLabel (code read)
open V19FiniteGateSet (basis)
open V19UniformEstimateCutoff (pairs)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule V19Abort.rule V19FiniteGateCompiler.precision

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


open V19RecordProofRoot (Family)
open V19TargetProofSourceKit (operation)
open V19GaugeProof (duration)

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
end OwfCommit.V19RecordProofData
