import OwfCommit.Circuits.Control.DeferPort
import OwfCommit.Machines.GateStreams.Control
import OwfCommit.Simulation.VerifierInput.Block

/-!
# Uniform generation of the deferred call

A source circuit is given by its data width, record width, instruction
count and an indexed description of each source instruction. A single
finite, polynomially clocked classical program emits the physical packet.
Neither a list of histories nor a generator for the target is input.
-/
namespace OwfCommit.CircuitDefer

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmBit
open GateArithmeticTable (room lift source extended)
open UniformWordMachine (Machine Result)
open WordAlgorithmPredicate (natEq iteWord)
open WordAlgorithmSequence (serial)
open FiniteGateSet
open GateStream (rawStep encodeStep)
open VerifierInputList (Commands)
open WordAlgorithmList (concatenate)
open GateStreamCodeCommands (one cons flat cnot toffoli)
open GateStreamCodeNative (lifted)

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.AdaptiveInstructionLayer.block
  OwfCommit.AdaptiveInstructionLayer.latch from OwfCommit.Circuits.AdaptiveControl.AdaptiveInstructionLayer

/-- Four instruction tags, three unary addresses and the original
uncontrolled data word. Unused fields are set to zero or empty. -/
structure Descriptor where
  quantum : Bool
  extra : Bool
  j : ℕ
  a : ℕ
  b : ℕ
  code : List RawStep

def describe {q s : ℕ} : Op q s → Descriptor
  | .gates none w => ⟨true,false,0,0,0,w.map rawStep⟩
  | .gates (some j) w => ⟨true,true,j.val,0,0,w.map rawStep⟩
  | .save j (.measure i) => ⟨false,false,j.val,i.val,0,[]⟩
  | .save j (.nand a b _ _) => ⟨false,true,j.val,a.val,b.val,[]⟩

def render (q s : ℕ) (d : Descriptor) : List RawStep :=
  let J := q+d.j
  let latch : List RawStep := [⟨.cnot J (q+s),false⟩]
  if d.quantum then
    if d.extra then
      if d.code.length = 0 then [] else
        latch ++ d.code.flatMap (lifted (q+s)) ++ latch
    else d.code
  else
    if d.extra then
      if d.a = d.b then
        [⟨.cnot (q+d.a) J,false⟩,⟨.x J,false⟩]
      else [⟨.toffoli (q+d.a) (q+d.b) J,false⟩,⟨.x J,false⟩]
    else [⟨.cnot d.a J,false⟩]

theorem raw_emit {q s : ℕ} (a : Op q s) :
    a.emit.map rawStep = render q s (describe a) := by
  cases a with
  | gates c w =>
    cases c with
    | none =>
      simp only [Op.emit,switch,CHVStartupWirePadding.padWord,List.map_map,Function.comp_def,
        CHVStartupWirePadding.padStep_raw]
      rfl
    | some j =>
      cases w with
      | nil => rfl
      | cons g l =>
        rw [Op.emit,switch,OwfCommit.AdaptiveInstructionLayer.block,
          List.map_append,List.map_append,GateStreamCodeNative.word]
        simp only [CHVStartupWirePadding.padWord,List.map_map,Function.comp_def,
          CHVStartupWirePadding.padStep_raw]
        rfl
  | save j src =>
    cases src with
    | measure i => rfl
    | nand a b ha hb =>
      by_cases eq : a = b
      · subst b
        rw [Op.emit,Source.emit,conjunction,dite_eq_left rfl]
        simp only [render,describe,ite_true,Bool.false_eq_true,ite_false]
        rfl
      · have ne : a.val ≠ b.val := fun h => eq (Fin.ext h)
        rw [Op.emit,Source.emit,conjunction,dite_eq_right eq]
        simp only [render,describe,ite_true,Bool.false_eq_true,ite_false,ne]
        rfl

variable {X : Type} {r q s : X → ℕ} {u : X → Word}

/-- Uniform, indexed access to the source instruction only. -/
structure Given (r : X → ℕ) (u : X → Word) (d : X → Descriptor) : Prop where
  quantum : Computes r u (fun x => [(d x).quantum])
  extra : Computes r u (fun x => [(d x).extra])
  j : Computes r u (digits fun x => (d x).j)
  a : Computes r u (digits fun x => (d x).a)
  b : Computes r u (digits fun x => (d x).b)
  code : Commands r u (fun x => (d x).code)

private theorem chooseCodes {b : X → Bool} {a c : X → List RawStep}
    (h : Fits r u) (test : Computes r u (fun x => [b x]))
    (yes : Commands r u a) (no : Commands r u c) :
    Commands r u (fun x => if b x then a x else c x) := by
  apply (byBit h test yes no).output
  intro x
  by_cases e : b x = true <;> simp [e]

private theorem eqCodes {m n : X → ℕ} {a c : X → List RawStep}
    (h : Fits r u) (M : Computes r u (digits m)) (N : Computes r u (digits n))
    (yes : Commands r u a) (no : Commands r u c) :
    Commands r u (fun x => if m x = n x then a x else c x) := by
  apply (iteWord h (natEq h M N) yes no).output
  intro x
  by_cases e : m x = n x <;> simp [e]

theorem render_uniform {d : X → Descriptor} (h : Fits r u)
    (Q : Computes r u (digits q)) (S : Computes r u (digits s)) (D : Given r u d) :
    Commands r u (fun x => render (q x) (s x) (d x)) := by
  have F : Computes r u (fun _ => [false]) := literal h [false]
  have empty : Commands r u (fun _ => []) := literal h [false]
  have J := plus h Q D.j
  have A := plus h Q D.a
  have B := plus h Q D.b
  have L := one h (cnot h F J (plus h Q S))
  have K := GateStreamCodeControl.whole h (plus h Q S) D.code
  have controlled := eqCodes h (WordAlgorithmSequence.count h D.code) (number h 0) empty
    (concatenate h (concatenate h L K) L)
  have flipCode := one h (GateStreamCodeCommands.x h F J)
  have nandCode := eqCodes h D.a D.b (cons h (cnot h F A J) flipCode)
    (cons h (toffoli h F A B J) flipCode)
  exact chooseCodes h D.quantum (chooseCodes h D.extra controlled D.code)
    (chooseCodes h D.extra nandCode (one h (cnot h F D.a J)))

abbrev counts (A : ∀ x, Program (q x) (s x)) (x : X) := (A x).length

/-- A size function r and an input u parameterize the ordinary finite
classical routines. The slot routine receives a prefixed unary index. -/
structure Uniform (r : X → ℕ) (u : X → Word) (A : ∀ x, Program (q x) (s x)) : Prop where
  data : Computes r u (digits q)
  records : Computes r u (digits s)
  count : Computes r u (digits (counts A))
  slot : Given (source (counts A) r) (extended (counts A) u)
    (fun i => describe ((A i.1).get i.2))

variable {A : ∀ x, Program (q x) (s x)}

theorem Uniform.forward (U : Uniform r u A) (h : Fits r u) :
    Commands r u (fun x => (compile (A x)).map rawStep) := by
  have C := render_uniform (room h U.count) (lift h U.count U.data)
    (lift h U.count U.records) U.slot
  have F := flat h U.count
    (f := fun x i => render (q x) (s x) (describe ((A x).get i))) C
  apply F.output
  intro x
  apply congrArg (serial encodeStep)
  simp only [compile,List.map_flatMap,← raw_emit]
  let f := fun a : Op (q x) (s x) => a.emit.map rawStep
  change (List.finRange (A x).length).flatMap (f ∘ (A x).get) = (A x).flatMap f
  rw [List.flatMap_def,← List.ofFn_eq_map,← List.map_ofFn,List.ofFn_get,List.flatMap_def]

theorem Uniform.bytes (U : Uniform r u A) (h : Fits r u) :
    Computes r u (fun x => GateStream.encode (packet (A x))) := by
  have fields : VerifierInputBlock.Fields r u (fun x => packet (A x)) :=
    ⟨plus h (plus h U.data U.records) (number h 2),U.forward h,
      literal h [false],literal h [false]⟩
  exact fields.bytes h

end OwfCommit.CircuitDefer
