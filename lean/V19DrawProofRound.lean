import V19DrawProofCompute
import V19RoundProofInput

/-! Instantiate the fixed fair register at the public round input scale.
Its exact width is computable before sampling. The resulting routines also
work when the round and fair data are fields of a larger input. -/
namespace OwfCommit.V19DrawProofRound

open GuessCircuitCost HamiltonianProtocol MatrixGuess
open V19StackProofCode V19StackProofUnary
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofSlice
open V19RoutineProofTable (Given)
open V19RoutineProofSequence (Data)
open V19HonestProofCases (Bit)
open V19RankProofTable (tableOf)
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19RoundProofInput (Term roomFor parameter vertices)
open V19DrawProofBits

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F}
    (f : FunctionFamily d) (C : Code I) (W : WidthCode d)

local notation "P" => V19PublicTheorem.protocol I.wire f

include C W in
theorem fairWidth : Term (fun J => width P J.n J.h) :=
  V19DrawProofCompute.compute_width P roomFor parameter vertices
    (V19HonestProofPrograms.build f C W roomFor parameter).sendCoins

include C W in
theorem polynomial : Poly Round.size (fun J => width P J.n J.h) :=
  size roomFor (fairWidth f C W)

def Readable {X : Type} (r : X → ℕ) (u : X → Word) (J : X → Round)
    (x : ∀ i, Bits (width P (J i).n (J i).h)) : Prop :=
  Bit r u (fun i => guess (x i)) ∧
  Data r u (fun _ => ones) (fun i => tableOf (perm P (J i).n (J i).h (x i))) ∧
  Given r u (fun i => entries (J i).h)
    (fun i j => List.ofFn (tapes P (J i).n (J i).h (x i) ((edgeOrder _).get j)))

include C W in
theorem fields {X : Type} {r : X → ℕ} {u : X → Word} {J : X → Round}
    {x : ∀ i, Bits (width P (J i).n (J i).h)}
    (input : Fits r u) (bound : Poly r (fun i => (J i).size))
    (R : Computes r u (fun i => V19RoundInput.input (J i)))
    (D : Computes r u (fun i => List.ofFn (x i))) :
    Readable (I := I) f r u J x := by
  have N := R.seq ((parameter.restrict J).raise bound)
  have H := R.seq ((vertices.restrict J).raise bound)
  exact V19DrawProofCompute.extract P (x := x) input N H
    (V19HonestProofPrograms.build f C W input N).sendCoins D

/-- A concrete pair of the public round and its one register of fair bits. -/
abbrev Sample (Q : BitProtocol) := (J : Round) × Bits (width Q J.n J.h)

def query {Q : BitProtocol} (s : Sample Q) : Word :=
  joinWords (V19RoundInput.input s.1) (List.ofFn s.2)

include C W in
theorem ready :
    Fits (fun s : Sample P => s.1.size) query ∧
    Readable (I := I) f (fun s : Sample P => s.1.size) query Sigma.fst Sigma.snd := by
  let j := fun s : Sample P => s.1
  have D : Fits (fun s : Sample P => s.1.size) (fun s => List.ofFn s.2) := by
    simp only [Fits,List.length_ofFn]
    exact (polynomial f C W).restrict j
  have input := joinBound (Poly.restrict roomFor j) D
  obtain ⟨R,T⟩ := split input
  exact ⟨input,fields f C W (J := j) (x := Sigma.snd) input (self _) R T⟩

end OwfCommit.V19DrawProofRound
