import OwfCommit.Recording.Construction.Reserve
import OwfCommit.Extraction.PrefixCircuit.Length
import OwfCommit.Recording.ResponseSampler.Physical
import OwfCommit.Extraction.BranchCircuits.Schedule
import OwfCommit.Extraction.BranchCircuits.Report
import OwfCommit.Extraction.QuerySuffix.Size

/-! Bounds for the entire transcript and the word size chosen before any path is sampled. Only the terminal routine needs the final majorant. -/
namespace OwfCommit.RecorderConstructionSizes

open PublicHashKey (Index)
open IndexedWireHash (Code)
open SenderMachine (interpreter)
open UniformCollisionRegistration (Request)
open TargetReductionRequest (cutoff)
open ResponseSamplerFlow (size message)
open ResponseSamplerRoutines (Domain)
open ResponseSamplerPlacement (Installation)
open ResponseSamplerResolve (input)
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmGrowth (Poly)
open TargetReductionSchedule (Num)
open RecorderControllerBudget (Budget)
open scoped Classical
open FairTapeMachine (WidthCode)
open LengthNormalization (Secure)
open RecorderConstructionReserve (dominate)
open PrefixCircuit (initialBound)
open QuerySuffixSize (limit)
open BranchCircuitReport (total)
open TreeSourceExtraction (pivots)
open ThresholdParameters (output)
open TargetReductionRequest (normal)
open ResponseSamplerResolve (device)
open PublicTheorem (protocol)
open BranchCircuitNative (Enough)
open SourceJobSource (selected)
open ProtectedMiss (sitesAt)
open RowSynthesisRows (coin)
open EffectBound (precision)
open ResponseSamplerFlow (size message)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option maxRecDepth 3000
set_option maxHeartbeats 1700000
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (a : Request interpreter) (N : ℕ)

def prior (z : ℕ → ℕ) (i : ℕ) :=
  QueryPrefix.limit a.sender I f i (initialBound a.sender I f i (z i))

def queried (z : ℕ → ℕ) (i : ℕ) :=
  total a.sender i (pivots i (d i)) (output i 0) (prior I f a z i)

def finish (z : ℕ → ℕ) (i : ℕ) := limit a.sender I f i (queried I f a z i)

structure Limits where
  traffic : ℕ → ℕ
  fit : ∀ i, HonestImplementationTraffic.Width (ExchangeGrammar.rule I.wire f) i (traffic i)
  first : Poly (@size _ N : Domain I N → ℕ) (fun x => prior I f a traffic (size x))
  cap : Domain I N → ℕ
  code : Num size message cap
  ample : ∀ x, finish I f a traffic (size x) ≤ cap x

variable {I f} (hf : Secure f) (C : Code I) (W : WidthCode d)

include hf C W in
theorem sizes : Nonempty (Limits I f a N) := by
  obtain ⟨H,S,_⟩ := input C N
  obtain ⟨z,fit,F⟩ := PrefixCircuit.reserve hf C W a.sender H S
  obtain ⟨M,L⟩ := BranchCircuitSchedule.dimensions W H S
  have growth : Poly (@size _ N : Domain I N → ℕ) (fun x => queried I f a z (size x)) :=
    BranchCircuitReport.poly a.sender (WordAlgorithmJoin.size H S)
      (WordAlgorithmJoin.size H M) (WordAlgorithmJoin.size H L) F
  obtain ⟨cap,U,room⟩ := dominate H S (QuerySuffixSize.limit_poly C W a.sender f H S growth)
  exact ⟨⟨z,fit,F,cap,U,room⟩⟩

variable {a N} (q : ℕ+) (large : cutoff I f ≤ N)
  (cfg : CHVDiscreteCut.Parameters) (t : ℕ)
  (L : Limits I f a N) (extra : Domain I N → ℕ)

abbrev regular (x : Domain I N) := normal I f (size x) (large.trans x.property)

structure Space (x : Domain I N) (k : ℕ) : Prop where
  ordinary : ResponseSamplerAllowance.Enough hf C W a.sender (size x)
    (device I f q a large x).W k
  early : extra x ≤ k
  label : output (size x) 0 + pivots (size x) (d (size x)) ≤ k
  queries : ∀ (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count (size x)))
    (site : Fin (sitesAt I f (size x))),
    Enough hf C W (protocol I.wire f) a.sender (size x) k (selected I f (size x) i site)
      (coin cfg (regular large x)) (precision (pivots (size x) (d (size x))) (size x) t)
      (pivots (size x) (d (size x))) (output (size x) 0) (prior I f a L.traffic (size x))

theorem reserve (E : Num size message extra) :
    ∃ floor, Num size message floor ∧
      ∀ x k, floor x ≤ k → Space hf C W q large cfg t L extra x k := by
  obtain ⟨H,S,_⟩ := input C N
  have K := ResponseSamplerPhysical.slots (C := C) (W := W) (q := q) (a := a) (large := large)
  obtain ⟨c,U,entry⟩ := ResponseSamplerAllowance.room hf C W a.sender H S S K
  obtain ⟨M,Z⟩ := BranchCircuitSchedule.dimensions W H S
  obtain ⟨l,b,covers⟩ := BranchCircuitSchedule.reserve hf C W (protocol I.wire f)
    a.sender cfg t (regular large) H S L.first
  have rows := times H (number H l) (power H (plus H S (number H 1)) b)
  refine ⟨_,plus H (plus H U E) (plus H (plus H Z M) rows),?_⟩
  intro x k hk
  refine ⟨(entry x).mono ?_,?_,?_,fun i site => covers x i site k ?_⟩ <;> omega

end

end OwfCommit.RecorderConstructionSizes
