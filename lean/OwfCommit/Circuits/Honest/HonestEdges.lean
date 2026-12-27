import OwfCommit.Circuits.Honest.HonestReduction
import OwfCommit.Simulation.QueryCompiler.Payload
import OwfCommit.Simulation.QueryCompiler.Graph
import OwfCommit.Arguments.GraphAccess.Wire

/-!
# Honest graph operations on arbitrary commitment transcripts

Each edge uses an independent section of the tape. The relabeling of
the witness order is computed before marking graph edges. The public
challenge selects the ordinary full or cycle response wire encoding.
-/

namespace OwfCommit.CircuitHonest.Edges

open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits)
open WordAlgorithmLoop (Range)
open WordAlgorithmTable (Given table)
open WordAlgorithmTrace (record)
open WordAlgorithmSequence (serial)
open WordAlgorithmFields (fields)
open WordAlgorithmRelease (literal)
open WordAlgorithmBit (byBit)
open GateArithmeticTable (room source lift)
open GateArithmeticPacket (cat)
open HonestImplementationCases (Bit)
open HonestImplementationTiming (Protocol)
open GraphAccessCycle (liftWord)
open GraphAccessBasic (Traces traceAt)
open VerifierQueryBinary (count)
open VerifierQueryEdge (Permutation endpoints image)
open StringCommitment (Generated)
open HamiltonianProtocol
open MatrixGuess (entries)
open private OwfCommit.GraphWire.edgeVector OwfCommit.GraphWire.cycleEntries
  OwfCommit.GraphWire.encodeMarked from OwfCommit.Arguments.Graph.GraphWire

set_option maxHeartbeats 950000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false

variable {P : BitProtocol} {X : Type} {r n h : X → ℕ} {u : X → Message}
    {π σ : ∀ x, Relabeling (h x)} {g : ∀ x, Graph (h x)}
    {s : ∀ x, Edge (h x) → Bits (P.senderCoins (n x))}
    {a : ∀ x, Edge (h x) → Bits (P.receiverCoins (n x))}
    {t : ∀ x, Commitments (h x)} {b : X → Bool}

abbrev edge {m : ℕ} (i : Fin (entries m)) : Edge m := (edgeOrder m).get i

def graphWord {m : ℕ} (G : Graph m) := List.ofFn (fun i => G (edge i))

def tapes {m k : ℕ} (z : Edge m → Bits k) : Message :=
  fields fun i => List.ofFn (z (edge i))

def logs {m : ℕ} (t : Commitments m) : Message :=
  serial record (List.ofFn (fun i => t (edge i)))

abbrev Grid (r : X → ℕ) (u : X → Message) {h : X → ℕ} (g : ∀ x, Graph (h x)) :=
  Given r u (fun x => entries (h x)) (fun x i => [g x (edge i)])

abbrev Tapes (r : X → ℕ) (u : X → Message) {h k : X → ℕ}
    (v : ∀ x, Edge (h x) → Bits (k x)) :=
  Given r u (fun x => entries (h x)) (fun x i => List.ofFn (v x (edge i)))

theorem readTapes {k : X → ℕ} {v : ∀ x, Edge (h x) → Bits (k x)} (input : Fits r u)
    (H : Computes r u (digits h)) (V : Computes r u (fun x => tapes (v x))) :
    Tapes r u v := by
  let m := fun x => entries (h x)
  have K := count input H
  exact WordAlgorithmRecords.get (n := fun i : Range m => m i.1)
    (v := fun i j => List.ofFn (v i.1 (edge j))) (i := fun i => i.2)
    (room input K) (liftWord input K V) (GateArithmeticTable.index input K)

theorem compose (input : Fits r u) (H : Computes r u (digits h))
    (A : Permutation r u π) (B : Permutation r u σ) :
    Permutation r u (fun x => (π x).trans (σ x)) := by
  have D := room input H
  have J := GateArithmeticTable.index input H
  have I := image (π := fun i : Range h => π i.1) (a := fun i => i.2) D (liftWord input H A) J
  have Q := image (π := fun i : Range h => σ i.1) (a := fun i => π i.1 i.2) D (liftWord input H B) I
  exact WordAlgorithmData.vector (e := fun _ => StackProgramUnary.ones)
    (b := fun x i => (σ x (π x i)).val) input H Q

private theorem endpointsAt (input : Fits r u) (H : Computes r u (digits h))
    (A : Permutation r u π) {i : ∀ x, Fin (entries (h x))}
    (I : Computes r u (digits fun x => (i x).val)) :
    Computes r u (digits fun x => ((Edge.perm (π x)).symm (edge (i x))).val.1.val) ∧
      Computes r u (digits fun x => ((Edge.perm (π x)).symm (edge (i x))).val.2.val) := by
  obtain ⟨L,R⟩ := endpoints (i := i) input H I
  exact VerifierQueryGraph.relabeled (e := fun x => edge (i x)) input H A L R

theorem relabeledAt (input : Fits r u) (H : Computes r u (digits h))
    (G : Computes r u (fun x => graphWord (g x))) (A : Permutation r u π)
    {i : ∀ x, Fin (entries (h x))} (I : Computes r u (digits fun x => (i x).val)) :
    Bit r u (fun x => relabelGraph (π x) (g x) (edge (i x))) := by
  obtain ⟨L,R⟩ := endpointsAt (i := i) input H A I
  exact GraphAccessBasic.graphRead (e := fun x => (Edge.perm (π x)).symm (edge (i x)))
    (G := g) input H G L R

theorem relabeled (input : Fits r u) (H : Computes r u (digits h))
    (G : Computes r u (fun x => graphWord (g x))) (A : Permutation r u π) :
    Grid r u (fun x => relabelGraph (π x) (g x)) := by
  let m := fun x => entries (h x)
  have K := count input H
  exact relabeledAt (g := fun i : Range m => g i.1) (π := fun i => π i.1) (i := fun i => i.2)
    (room input K) (lift input K H) (liftWord input K G) (liftWord input K A)
    (GateArithmeticTable.index input K)

theorem marked (input : Fits r u) (H : Computes r u (digits h))
    (A : Permutation r u π) (B : Permutation r u σ) :
    Grid r u (fun x e => decide (e ∈ relabelCycle (σ x) (orderedCycle (π x)))) := by
  let m := fun x => entries (h x)
  have K := count input H
  have T := compose input H A B
  have D := room input K
  have J := GateArithmeticTable.index input K
  have V := lift input K H
  let τ := fun i : Range m => (π i.1).trans (σ i.1)
  obtain ⟨L,R⟩ := endpointsAt (π := τ) (i := fun i => i.2) D V (liftWord input K T) J
  apply (VerifierQueryGraph.cycleRead
    (e := fun i : Range m => (Edge.perm (τ i)).symm (edge i.2)) D V L R).output
  intro i
  simp only [τ,orderedCycle,← relabelCycle_trans]
  simp only [relabelCycle,Finset.mem_map_equiv]

theorem commitments (E : Protocol P) (rounds : Generated P.rounds)
    (input : Fits r u) (N : Computes r u (digits n)) (H : Computes r u (digits h))
    (G : Computes r u (fun x => graphWord (g x))) (A : Permutation r u π)
    (S : Tapes r u s) (R : Tapes r u a) :
    Traces r u (fun x => honestCommit P (n x) (g x) (π x) (s x) (a x)) := by
  let m := fun x => entries (h x)
  have K := count input H
  let z := fun i : Range m => (⟨n i.1,relabelGraph (π i.1) (g i.1) (edge i.2),
    s i.1 (edge i.2),a i.1 (edge i.2)⟩ : Trial P)
  have T := history E rounds (room input K) z (lift input K N) (relabeled input H G A) S R
  exact WordAlgorithmData.vector (e := fun _ => record)
    (b := fun x i => honestCommit P (n x) (g x) (π x) (s x) (a x) (edge i)) input K T

/-- This is the response for an arbitrary supplied history. It does not use
the receiver coins or require that earlier replies were honest. -/
def response (P : BitProtocol) (n : ℕ) {h : ℕ} (g : Graph h) (σ π : Relabeling h)
    (s : Edge h → Bits (P.senderCoins n)) (t : Commitments h) (b : Bool) : Message :=
  if b then GraphWire.encode (.cycle ⟨relabelCycle π (orderedCycle σ),
      fun e => P.openBit n true (s e.val) (t e.val)⟩)
  else GraphWire.encode (.full ⟨π,fun e => P.openBit n (relabelGraph π g e) (s e) (t e)⟩)

private theorem mark_entry {k : ℕ} (C : Cycle k) (w : Edge k → Message) (e : Edge k) :
    OwfCommit.GraphWire.encodeMarked
      (OwfCommit.GraphWire.cycleEntries ⟨C,fun i => w i.val⟩ e) =
      if decide (e ∈ C) then true :: GraphWire.frame (w e) else [false] := by
  by_cases he : e ∈ C <;>
    simp [OwfCommit.GraphWire.encodeMarked,OwfCommit.GraphWire.cycleEntries,he]

theorem compute (E : Protocol P) (input : Fits r u) (N : Computes r u (digits n))
    (H : Computes r u (digits h)) (G : Computes r u (fun x => graphWord (g x)))
    (A : Permutation r u π) (O : Permutation r u σ) (S : Tapes r u s)
    (T : Traces r u t) (B : Bit r u b) :
    Computes r u (fun x => response P (n x) (g x) (σ x) (π x) (s x) (t x) (b x)) := by
  let m := fun x => entries (h x)
  let e := fun i : Range m => edge i.2
  let witness := fun x a j => P.openBit (n x) a (s x j) (t x j)
  let f := fun x j => relabelGraph (π x) (g x) j
  let C := fun x => relabelCycle (π x) (orderedCycle (σ x))
  have K := count input H
  have D := room input K
  have N' := lift input K N
  have F := traceAt (t := fun i : Range m => t i.1) (i := fun i => i.2) D
    (liftWord input K T) (GateArithmeticTable.index input K)
  have V := invoke (t := fun i => t i.1 (e i)) (b := fun i => f i.1 (e i))
    (v := fun i => witness i.1 (f i.1 (e i)) (e i))
    D E.code.opening N' F (relabeled input H G A) S (literal D []) (fun _ => E.code.opening_ok ..)
  have W := invoke (t := fun i => t i.1 (e i)) (b := fun _ => true)
    (v := fun i => witness i.1 true (e i))
    D E.code.opening N' F (literal D [true]) S (literal D []) (fun _ => E.code.opening_ok ..)
  have Y := WordAlgorithmRecords.build (v := fun x i => witness x (f x (edge i)) (edge i)) input K V
  have L := VerifierQueryPayload.vertices input H A
  have full := cat input (literal input [false]) (cat input L Y)
  have mark := byBit D (marked input H O A)
    (cat D (literal D [true]) (WordAlgorithmScan.wrap D W)) (literal D [false])
  have Z := table (f := fun x i => if decide (edge i ∈ C x) then
    true :: GraphWire.frame (witness x true (edge i)) else [false]) input K mark
  have cycle := cat input (literal input [true]) Z
  apply (byBit input B cycle full).output
  intro x
  dsimp only [response]
  split
  · rw [GraphWire.encode,VerifierQueryBinary.vector_eq]
    simp only [List.singleton_append]
    exact congrArg (List.cons true) (congrArg (List.flatMap · (List.finRange (m x)))
      (funext fun i => (mark_entry (C x) (witness x true) (edge i)).symm))
  · rfl

end OwfCommit.CircuitHonest.Edges
