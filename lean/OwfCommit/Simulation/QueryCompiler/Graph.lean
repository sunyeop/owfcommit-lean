import OwfCommit.Simulation.QueryCompiler.Edge
import OwfCommit.Simulation.Randomness.Trial

/-! Use the inverse permutation to read the canonical undirected edge.
This computes the graph and cycle bits for the fixed-tape protocol. -/
namespace OwfCommit.VerifierQueryGraph

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift source extended)
open WordAlgorithmSum (logTwo numEq testLt modulo)
open GateArithmeticPacket (cat)
open WordAlgorithmPredicate (Checks natEq natLt iteWord transfer)
open WordAlgorithmScan (wrap project)
open WordAlgorithmTrace (record)
open WordAlgorithmSequence (Data serial)
open HonestImplementationCases (Bit)
open NPRowCodec (encodeNat encodeTranscript)
open HamiltonianProtocol MatrixGuess GuessCircuitCost
open AdaptiveVerifierProgram (History request)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open VerifierQueryEdge (endpoints Permutation preimage)
open VerifierQueryBinary (count)
open SimulatorCoinsTrial (graph)

variable {X : Type} {r h : X → ℕ} {u : X → Word}
    {σ : ∀ x, Relabeling (h x)} {e : ∀ x, Edge (h x)}

theorem relabeled (input : Fits r u) (H : Computes r u (digits h))
    (T : Permutation r u σ) (A : Computes r u (digits fun x => (e x).val.1.val))
    (B : Computes r u (digits fun x => (e x).val.2.val)) :
    Computes r u (digits fun x => ((Edge.perm (σ x)).symm (e x)).val.1.val) ∧
    Computes r u (digits fun x => ((Edge.perm (σ x)).symm (e x)).val.2.val) := by
  have D := preimage (a := fun x => (e x).val.1) input H T A
  have E := preimage (a := fun x => (e x).val.2) input H T B
  refine ⟨numEq (testLt input D E D E) ?_,numEq (testLt input D E E D) ?_⟩
  · intro x
    change _ = (Edge.relabel (σ x).symm (e x)).val.1.val
    by_cases p : (σ x).symm (e x).val.1 < (σ x).symm (e x).val.2
    · rw [ite_eq_left (Fin.lt_def.mp p),Edge.relabel,Edge.between,dite_eq_left p]
    · rw [ite_eq_right (mt Fin.lt_def.mpr p),Edge.relabel,Edge.between,dite_eq_right p]
  · intro x
    change _ = (Edge.relabel (σ x).symm (e x)).val.2.val
    by_cases p : (σ x).symm (e x).val.1 < (σ x).symm (e x).val.2
    · rw [ite_eq_left (Fin.lt_def.mp p),Edge.relabel,Edge.between,dite_eq_left p]
    · rw [ite_eq_right (mt Fin.lt_def.mpr p),Edge.relabel,Edge.between,dite_eq_right p]

theorem graphRead {G : ∀ x, Graph (h x)} (input : Fits r u)
    (H : Computes r u (digits h)) (V : Computes r u (fun x => RoundInput.adjacency (G x)))
    (A : Computes r u (digits fun x => (e x).val.1.val))
    (B : Computes r u (digits fun x => (e x).val.2.val)) :
    Bit r u (fun x => G x (e x)) := by
  let f := fun x (j : Fin (h x*h x)) =>
    let (a,b) := finProdFinEquiv.symm j
    if good : a < b then G x ⟨(a,b),good⟩ else false
  have I := plus input B (times input H A)
  apply (readBit (v := f) (i := fun x => finProdFinEquiv (e x).val) input V I).output
  intro x
  simp only [f,Equiv.symm_apply_apply,(e x).property,dite_true]

theorem cycleRead (input : Fits r u) (H : Computes r u (digits h))
    (A : Computes r u (digits fun x => (e x).val.1.val))
    (B : Computes r u (digits fun x => (e x).val.2.val)) :
    Bit r u (fun x => decide (e x ∈ canonicalCycle (h x))) := by
  have L := natEq input (modulo input (plus input (minus input H B) A) H) (number input 1)
  have R := natEq input (modulo input (plus input (minus input H A) B) H) (number input 1)
  apply (byBit input L (literal input [true]) R).output
  intro x
  simp only [canonicalCycle,Finset.mem_filter,Finset.mem_univ,true_and,SimpleGraph.cycleGraph_adj',
    Fin.val_sub]
  by_cases yes : (h x - (e x).val.2.val + (e x).val.1.val) % h x = 1 <;> simp [yes]

variable {J : X → Round} {π : ∀ x, Relabeling (J x).h}
    {i : ∀ x, Fin (entries (J x).h)} {g : X → Bool}

theorem graphBit (input : Fits r u) (scale : Poly r (fun x => (J x).size))
    (R : Computes r u (fun x => RoundInput.input (J x))) (T : Permutation r u π)
    (I : Computes r u (digits fun x => (i x).val)) :
    Bit r u (fun x => relabelGraph (π x) (J x).graph ((edgeOrder (J x).h).get (i x))) := by
  have H := R.compose (f := J) RoundInputCodeInput.vertices scale
  have V := R.compose (f := J) RoundInputCodeInput.fields.2.2.2.2 scale
  obtain ⟨A,B⟩ := endpoints (i := i) input H I
  let e := fun x => (edgeOrder (J x).h).get (i x)
  obtain ⟨C,D⟩ := relabeled (e := e) input H T A B
  exact graphRead (e := fun x => (Edge.perm (π x)).symm (e x)) (G := fun x => (J x).graph)
    input H V C D

theorem cycleBit (input : Fits r u) (H : Computes r u (digits fun x => (J x).h))
    (T : Permutation r u π) (I : Computes r u (digits fun x => (i x).val)) :
    Bit r u (fun x => decide ((edgeOrder (J x).h).get (i x) ∈ orderedCycle (π x))) := by
  obtain ⟨A,B⟩ := endpoints (i := i) input H I
  let e := fun x => (edgeOrder (J x).h).get (i x)
  obtain ⟨C,D⟩ := relabeled (e := e) input H T A B
  apply (cycleRead (e := fun x => (Edge.perm (π x)).symm (e x)) input H C D).output
  intro x
  simp only [e,orderedCycle,relabelCycle,Finset.mem_map_equiv]

theorem bit (input : Fits r u) (scale : Poly r (fun x => (J x).size))
    (R : Computes r u (fun x => RoundInput.input (J x))) (T : Permutation r u π)
    (G : Bit r u g) (I : Computes r u (digits fun x => (i x).val)) :
    Bit r u (fun x => graph (J x) (g x) (π x) ((edgeOrder (J x).h).get (i x))) := by
  have H := R.compose (f := J) RoundInputCodeInput.vertices scale
  have A := cycleBit (J := J) (i := i) input H T I
  have B := graphBit (J := J) (i := i) input scale R T I
  apply (byBit input G A B).output
  intro x
  dsimp only [graph]
  cases g x <;> rfl

theorem graphTable (input : Fits r u) (scale : Poly r (fun x => (J x).size))
    (R : Computes r u (fun x => RoundInput.input (J x))) (T : Permutation r u π)
    (G : Bit r u g) :
    Given r u (fun x => entries (J x).h)
      (fun x i => [graph (J x) (g x) (π x) ((edgeOrder (J x).h).get i)]) := by
  have H := R.compose (f := J) RoundInputCodeInput.vertices scale
  have N := count input H
  let p := fun j : Range (fun x => entries (J x).h) => j.1
  have D := room input N
  have K := WordAlgorithmPair.tail D
  exact bit (J := fun j => J (p j)) (π := fun j => π (p j)) (i := fun j => j.2)
    D (scale.restrict p) (K.seq (R.restrict p)) (K.seq (T.restrict p))
    (K.seq (G.restrict p)) (GateArithmeticTable.index input N)

end OwfCommit.VerifierQueryGraph
