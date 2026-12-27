import OwfCommit.Strings.External.ReflectReference

/-!
# A uniform readout reflection at every string length

The acceptance machine is common to all rows and string positions.
The gate writer consumes just the fields of an ordinary read request.
The assumed sender generator supplies no phase oracle.
-/
namespace OwfCommit.LengthReflect

open StringCommitment (Sender Row Request Uniform)
open WordAlgorithmCalc (Computes)
open WordAlgorithmGrowth (Poly)
open WordAlgorithmJoin (digits number size)
open WordAlgorithmSub (minus)
open WordAlgorithmFlush (fits_of_computes)
open UniformWordMachine (Machine)
open VerifierInputList (Commands)
open GateStream (rawStep)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3100

variable {m : ℕ → ℕ} {A : Sender m}

theorem issued (a : Uniform A) (M : Machine) :
    Computes scale source (digits fun y => extra A M y.1 y.2) ∧
      Commands scale source (fun y => (steps A M y.1 y.2).map rawStep) := by
  have W := TerminalCircuitEmit.write M fit (generated a)
  have Q : Computes scale source (digits fun y => A.width y.1 + extra A M y.1 y.2) := W.width
  have R := a.width.get fit request.security
  refine ⟨WordAlgorithmSum.numEq (minus fit Q R) (fun _ => Nat.add_sub_cancel_left _ _),?_⟩
  let T := fun y : Domain => TerminalCircuitLocal.test (tests A y) M
    (TerminalCircuitRelease.header (source y))
  let b : ∀ y, Fin (T y).q := fun y => ⟨(T y).q - 2, by
    change A.width y.1 + extra A M y.1 y.2 - 2 < A.width y.1 + extra A M y.1 y.2
    unfold extra
    omega⟩
  have C := commands (r := scale) (u := source) (q := fun y => (T y).q)
    (fun y => (T y).read) (fun y => (T y).prepare) b fit W.read W.prepare
    (minus fit W.width (number fit 2))
  apply C.output
  intro y
  dsimp only [steps,readWord,evaluator,wire,physical,T,tests,b,header,source,
    TerminalCircuitLocal.test,TerminalCircuitMarker.size,TerminalCircuitMarker.width,marker,extra,
    Nat.add_zero]

theorem uniform (a : Uniform A) (M : Machine)
    {X : Type} {r n : X → ℕ} {u : X → Message} (x : X → Row)
    (Q : Request r u n (fun j => (x j).1) (fun j => (x j).2)) :
    Computes r u (digits fun j => extra A M (n j) (x j)) ∧
      Commands r u (fun j => (steps A M (n j) (x j)).map rawStep) := by
  let key := fun j => (n j,x j)
  have input : Computes r u (fun j => source (key j)) := message_computed x Q
  have h : Poly r (fun j => scale (key j)) := fits_of_computes input Q.fit
  obtain ⟨D,L⟩ := issued a M
  exact ⟨input.seq ((D.restrict key).raise h),input.seq ((L.restrict key).raise h)⟩

def implementation (a : Uniform A) : Implementation A where
  extra := extra A (machine a).choose
  steps := steps A (machine a).choose
  clean n x := clean A _ n x ((machine a).choose_spec n x)
  uniform := uniform a (machine a).choose

theorem Implementation.polynomial (I : Implementation A)
    {X : Type} {r n : X → ℕ} {u : X → Message} (x : X → Row)
    (Q : Request r u n (fun j => (x j).1) (fun j => (x j).2)) :
    Poly r (fun j => I.extra (n j) (x j)) ∧
      Poly r (fun j => (I.steps (n j) (x j)).length) := by
  obtain ⟨D,L⟩ := I.uniform x Q
  exact ⟨size Q.fit D,size Q.fit (WordAlgorithmSum.numEq
    (WordAlgorithmSequence.count Q.fit L) (fun _ => List.length_map _))⟩

end
end OwfCommit.LengthReflect
