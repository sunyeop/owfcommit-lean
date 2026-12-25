import V19CampaignProofReserve
import V19EarlyProofLength
import V19ResponderProofPhysical
import V19BranchProofSchedule
import V19BranchProofReport
import V19AfterProofSize

/-! Bounds for the entire transcript and the word size chosen before any path is sampled. Only the terminal routine needs the final majorant. -/
namespace OwfCommit.V19CampaignProofSizes

open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19UniformSender (interpreter)
open V19UniformCollisionRegistration (Request)
open V19TargetProofRequest (cutoff)
open V19ResponderProofFlow (size message)
open V19ResponderProofRoutines (Domain)
open V19ResponderProofPlacement (Installation)
open V19ResponderProofResolve (input)
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin V19RoutineProofMul
open V19RoutineProofGrowth (Poly)
open V19TargetProofSchedule (Num)
open V19RecordProofBudget (Budget)
open scoped Classical
open V19FairTapeMachine (WidthCode)
open V19PadProofNormalize (Secure)
open V19CampaignProofReserve (dominate)
open V19EarlyProof (initialBound)
open V19AfterProofSize (limit)
open V19BranchProofReport (total)
open V19SourceExtraction (pivots)
open V19Parameters (output)
open V19TargetProofRequest (normal)
open V19ResponderProofResolve (device)
open V19PublicTheorem (protocol)
open V19BranchProofNative (Enough)
open V19JobProofSource (selected)
open V19ProtectedMiss (sitesAt)
open V19EmitProofRows (coin)
open V19PropagateProof (precision)
open V19ResponderProofFlow (size message)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option maxRecDepth 3000
set_option maxHeartbeats 1700000
attribute [local irreducible] V19Grid.schedule V19Abort.rule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (a : Request interpreter) (N : ℕ)

def prior (z : ℕ → ℕ) (i : ℕ) :=
  V19BeforeProof.limit a.sender I f i (initialBound a.sender I f i (z i))

def queried (z : ℕ → ℕ) (i : ℕ) :=
  total a.sender i (pivots i (d i)) (output i 0) (prior I f a z i)

def finish (z : ℕ → ℕ) (i : ℕ) := limit a.sender I f i (queried I f a z i)

structure Limits where
  traffic : ℕ → ℕ
  fit : ∀ i, V19HonestProofTraffic.Width (V19Abort.rule I.wire f) i (traffic i)
  first : Poly (@size _ N : Domain I N → ℕ) (fun x => prior I f a traffic (size x))
  cap : Domain I N → ℕ
  code : Num size message cap
  ample : ∀ x, finish I f a traffic (size x) ≤ cap x

variable {I f} (hf : Secure f) (C : Code I) (W : WidthCode d)

include hf C W in
theorem sizes : Nonempty (Limits I f a N) := by
  obtain ⟨H,S,_⟩ := input C N
  obtain ⟨z,fit,F⟩ := V19EarlyProof.reserve hf C W a.sender H S
  obtain ⟨M,L⟩ := V19BranchProofSchedule.dimensions W H S
  have growth : Poly (@size _ N : Domain I N → ℕ) (fun x => queried I f a z (size x)) :=
    V19BranchProofReport.poly a.sender (V19RoutineProofJoin.size H S)
      (V19RoutineProofJoin.size H M) (V19RoutineProofJoin.size H L) F
  obtain ⟨cap,U,room⟩ := dominate H S (V19AfterProofSize.limit_poly C W a.sender f H S growth)
  exact ⟨⟨z,fit,F,cap,U,room⟩⟩

variable {a N} (q : ℕ+) (large : cutoff I f ≤ N)
  (cfg : V19CHVDiscreteCut.Parameters) (t : ℕ)
  (L : Limits I f a N) (extra : Domain I N → ℕ)

abbrev regular (x : Domain I N) := normal I f (size x) (large.trans x.property)

structure Space (x : Domain I N) (k : ℕ) : Prop where
  ordinary : V19ResponderProofAllowance.Enough hf C W a.sender (size x)
    (device I f q a large x).W k
  early : extra x ≤ k
  label : output (size x) 0 + pivots (size x) (d (size x)) ≤ k
  queries : ∀ (i : Fin ((V19Grid.schedule I.wire f).copies.count (size x)))
    (site : Fin (sitesAt I f (size x))),
    Enough hf C W (protocol I.wire f) a.sender (size x) k (selected I f (size x) i site)
      (coin cfg (regular large x)) (precision (pivots (size x) (d (size x))) (size x) t)
      (pivots (size x) (d (size x))) (output (size x) 0) (prior I f a L.traffic (size x))

theorem reserve (E : Num size message extra) :
    ∃ floor, Num size message floor ∧
      ∀ x k, floor x ≤ k → Space hf C W q large cfg t L extra x k := by
  obtain ⟨H,S,_⟩ := input C N
  have K := V19ResponderProofPhysical.slots (C := C) (W := W) (q := q) (a := a) (large := large)
  obtain ⟨c,U,entry⟩ := V19ResponderProofAllowance.room hf C W a.sender H S S K
  obtain ⟨M,Z⟩ := V19BranchProofSchedule.dimensions W H S
  obtain ⟨l,b,covers⟩ := V19BranchProofSchedule.reserve hf C W (protocol I.wire f)
    a.sender cfg t (regular large) H S L.first
  have rows := times H (number H l) (power H (plus H S (number H 1)) b)
  refine ⟨_,plus H (plus H U E) (plus H (plus H Z M) rows),?_⟩
  intro x k hk
  refine ⟨(entry x).mono ?_,?_,?_,fun i site => covers x i site k ?_⟩ <;> omega

end

end OwfCommit.V19CampaignProofSizes
