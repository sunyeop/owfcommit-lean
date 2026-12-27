import OwfCommit.Circuits.Honest.HonestBase
import OwfCommit.Arguments.Implementation.Directed
import OwfCommit.Arguments.GraphAccess.Cycle

/-!
# Uniform NAND realization of the NP reduction

Read the directed permutation directly from the successful parser, then
replace every image by its three ports. The expanded permutation is the
one returned by the witness translator used in the argument. The public
graph circuit receives only the parameter and the statement.
-/

namespace OwfCommit.CircuitHonest

open CircuitBoolean (Family)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits plus number)
open WordAlgorithmMul (times)
open WordAlgorithmSum (numEq)
open WordAlgorithmPair (pack pair)
open WordAlgorithmFrame (leading)
open WordAlgorithmScan (prefixLen project)
open WordAlgorithmLoop (Range)
open WordAlgorithmFlush (fits_of_computes)
open StackProgramUnary (ones)
open GateArithmeticTable (room source)
open GraphAccessCycle (liftWord)
open VerifierInputField (after suffix)
open VerifierQueryEdge (Permutation image)
open PermutationIndexTable (tableOf)
open WordAlgorithmSequence (serial)
open UniformDirectedCompiler (Compiler statementInput witnessInput)
open ArgumentReduction (Relation GraphInstance)
open HamiltonianProtocol (Relabeling)
open DirectedHamiltonian (Expanded row phase liftOrder decodeOrder decodeGraph)
open GraphWire (parseVector frame)
open private OwfCommit.DirectedHamiltonian.parsePosition OwfCommit.DirectedHamiltonian.scanImages_result
  from OwfCommit.Arguments.Graph.DirectedHamiltonian

set_option maxHeartbeats 850000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false

namespace Order

local notation "readPos" => OwfCommit.DirectedHamiltonian.parsePosition

private theorem read {h : ℕ} {v tail : Message} {a : Fin h}
    (ok : readPos h v = some (a,tail)) : leading v = a.val ∧ after v = tail := by
  unfold OwfCommit.DirectedHamiltonian.parsePosition at ok
  rw [VerifierInputSource.unary_total] at ok
  by_cases len : leading v < v.length
  · by_cases good : leading v < h
    · simp [len,good] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact ⟨rfl,rfl⟩
    · simp [len,good] at ok
  · simp [len] at ok

private theorem images {h m : ℕ} {v tail : Message} {a : Fin m → Fin h}
    (ok : parseVector (readPos h) m v = some (a,tail)) (i : Fin m) :
    leading (after^[i.val] v) = (a i).val := by
  induction m generalizing v with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases p : readPos h v with
    | none => simp [parseVector,p] at ok
    | some pair =>
      obtain ⟨b,w⟩ := pair
      cases q : parseVector (readPos h) m w with
      | none => simp [parseVector,p,q] at ok
      | some pair =>
        obtain ⟨f,t⟩ := pair
        simp only [parseVector,p,q,Option.bind_eq_bind,Option.bind,Option.pure_def,
          Option.some.injEq,Prod.mk.injEq] at ok
        obtain ⟨rfl,rfl⟩ := ok
        obtain ⟨first,rest⟩ := read p
        cases i using Fin.cases with
        | zero => exact first
        | succ i =>
          rw [Fin.val_succ,Function.iterate_succ_apply,rest,Fin.cons_succ]
          exact ih q i

theorem decoded {k : ℕ} {w : Message} {π : Relabeling (k+1)}
    (ok : decodeOrder k w = some π) (i : Fin (k+1)) :
    leading (after^[i.val] w) = (π i).val := by
  unfold decodeOrder DirectedHamiltonian.scanOrder at ok
  simp only [OwfCommit.DirectedHamiltonian.scanImages_result] at ok
  cases p : parseVector (readPos (k+1)) (k+1) w with
  | none => simp [p] at ok
  | some pair =>
    obtain ⟨f,t⟩ := pair
    cases t with
    | cons b t => simp [p] at ok
    | nil =>
      rw [p] at ok
      dsimp only at ok
      split at ok
      · obtain rfl := Option.some.inj ok
        exact images p i
      · contradiction

private theorem remaining (w : Message) (i : ℕ) : (after^[i] w).length ≤ w.length := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',after,List.length_drop]
    omega

variable {X : Type} {r n k : X → ℕ} {u v w : X → Message}

private theorem skip (input : Fits r u) (V : Computes r u v) (N : Computes r u (digits n)) :
    Computes r u (fun x => after^[n x] (v x)) := by
  let a := fun x i => after^[i] (v x)
  apply WordAlgorithmLoop.iterate (state := a) input V N
  let f := fun i : Range n => a i.1 i.2.val
  have size : Fits (source n r) f :=
    ((fits_of_computes V input).restrict (fun i : Range n => i.1)).mono fun i => remaining ..
  exact (suffix size (identity _ f)).output fun _ => (Function.iterate_succ_apply' ..).symm

theorem directed {π : ∀ x, Relabeling (k x+1)} (input : Fits r u)
    (K : Computes r u (digits k)) (V : Computes r u v)
    (ok : ∀ x, decodeOrder (k x) (v x) = some (π x)) : Permutation r u π := by
  have H := plus input K (number input 1)
  have D := room input H
  have J := GateArithmeticTable.index input H
  have A := prefixLen D (skip D (liftWord input H V) J)
  exact WordAlgorithmData.vector (e := fun _ => ones) (b := fun x i => (π x i).val) input H
    (numEq A (fun i => decoded (ok i.1) i.2))

theorem expanded {π : ∀ x, Relabeling (k x+1)} (input : Fits r u)
    (K : Computes r u (digits k)) (T : Permutation r u π) :
    Permutation r u (fun x => liftOrder (π x)) := by
  let h := fun x => Expanded (k x)
  have H : Computes r u (digits h) := times input (plus input K (number input 1)) (number input 3)
  have D := room input H
  have J := GateArithmeticTable.index input H
  let a := fun i : Range h => i.2
  obtain ⟨A,B⟩ := ArgumentImplementationExpand.port_fields (k := fun i : Range h => k i.1) a D J
  have Q := image (π := fun i : Range h => π i.1) (a := fun i => row (a i))
    D (liftWord input H T) A
  exact WordAlgorithmData.vector (e := fun _ => ones)
    (b := fun x i => (liftOrder (π x) i).val) input H
    (plus D B (times D (number D 3) Q))

private theorem prepended (w v : Message) :
    UniformDirectedCompiler.field w ++ v = SharedOpening.reportFrame w v := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [UniformDirectedCompiler.field,List.cons_append,SharedOpening.reportFrame,ih]

private theorem prepend (input : Fits r u) (W : Computes r u w) (V : Computes r u v) :
    Computes r u (fun x => UniformDirectedCompiler.field (w x) ++ v x) :=
  (WordAlgorithmSlice.drop input (ArgumentImplementationObserve.reportEncoding input W V)
    (number input 1)).output fun _ => (prepended ..).symm

variable {R : Relation} (C : Compiler R)

theorem witness (input : Fits r u) (N : Computes r u (digits n))
    (V : Computes r u v) (W : Computes r u w) :
    Computes r u (fun x => C.toBinary.witness (n x) (v x) (w x)) := by
  have I : Computes r u (fun x => witnessInput (n x) (v x) (w x)) :=
    prepend input W (prepend input V N)
  have size := plus input (plus input N (HonestImplementationBits.len input V))
    (HonestImplementationBits.len input W)
  apply (WordAlgorithmTotal.machine input C.witnesses I size).2.1.output
  intro x
  rw [UniformDirectedCompiler.witness_run]
  rfl

/-- This routine computes the unique order obtained by the translator on
every input where it succeeds. The order is not provided as an input. -/
theorem translated (input : Fits r u) (N : Computes r u (digits n))
    (V : Computes r u v) (W : Computes r u w)
    {π : ∀ x, Relabeling (C.toBinary.toReduction.target (n x) (v x)).vertices}
    (ok : ∀ x, C.toBinary.toReduction.translate (n x) (v x) (w x) = some (π x)) :
    Permutation r u π := by
  let k := fun x => (decodeGraph (C.toBinary.statement (n x) (v x))).1
  let word := fun x => C.toBinary.witness (n x) (v x) (w x)
  have has (x) : ∃ σ, decodeOrder (k x) (word x) = some σ ∧ liftOrder σ = π x :=
    Option.map_eq_some_iff.mp (ok x)
  choose σ d e using has
  have K : Computes r u (digits k) :=
    numEq (ArgumentImplementationGraph.extract input (ArgumentImplementationGraph.statement C input N V)).1
      (by intro x; dsimp only [k]; rw [ArgumentImplementationGraph.parsed])
  have T := directed input K (witness C input N V W) d
  have same : (fun x => liftOrder (σ x)) = π := funext e
  exact same ▸ expanded input K T

end Order

end OwfCommit.CircuitHonest
