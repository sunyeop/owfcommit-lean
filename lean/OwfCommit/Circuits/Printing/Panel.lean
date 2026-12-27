import OwfCommit.Circuits.Printing.Machine

/-!
# Generating and reading a static circuit with charged TM0 calls

The generator sees just the unary length. It is total on all strings of
that length with identical output. Two header splits expose the native
tape. Further fixed machines validate it and fetch the placed gates.
-/
namespace OwfCommit.PrintedCircuit.Static

open CircuitFrames (unpack unpack_pack)
open CanonicalCircuit (readCircuit readCircuit_time)
open WordAlgorithmPair (pack pack_len)
open WordAlgorithmGrowth (Poly self const)
open WordAlgorithmJoin (digits)
open WordAlgorithmCalc (Computes Fits)
open UniformTuringMachine (Polynomial computes_iff unary_iff)
open VerifierInputField (peek)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000

/--
Finite routines for printing and interpreting one uniform circuit family.
A common polynomial clock bounds generation, parsing, validation and
indexed gate lookup.
-/
structure Panel (F : Family) where
  tape : ℕ → Message
  writer : Writer
  layout : ∀ v : Message, writer.output v =
    pack (F.data v.length) (pack (F.work v.length) (tape v.length))
  parsed : ∀ n, readCircuit (tape n) = some ⟨_,F.device n⟩
  size : Poly id F.size
  time : ℕ → ℕ
  bound : Poly id time
  print : Timed time writer.output
  head : Timed time headOf
  tail : Timed time restOf
  check : Timed time validate
  wires : Timed time (digits CanonicalCircuit.Validation.width)
  length : Timed time gates
  step : Timed time Reader.fetch

theorem Family.panel {F : Family} (h : F.Uniform) : Nonempty (Panel F) := by
  obtain ⟨s,p,r⟩ := h.printed
  let g := fun n => pack (F.data n) (pack (F.work n) (s n))
  have a : Computes id (digits id) g := ((unary_iff _).mp p).computes
  have u : Fits List.length (id : Message → Message) := self _
  have e : Computes List.length id (fun v => g v.length) :=
    (WordAlgorithmLength.length u).seq (a.restrict List.length)
  let W : Writer := ⟨_,(computes_iff _).mpr e⟩
  let fs := [W.output,headOf,restOf,validate,digits CanonicalCircuit.Validation.width,gates,Reader.fetch]
  have k : ∀ f ∈ fs, Polynomial List.length id f := by
    simp only [fs,List.forall_mem_cons]
    exact ⟨W.time,Reader.split.1,Reader.split.2,readCircuit_time,
      Reader.access.1,Reader.access.2.1,Reader.access.2.2,fun _ e => by cases e⟩
  obtain ⟨t,b,z⟩ := common_time fs k
  simp only [fs,List.forall_mem_cons] at z
  obtain ⟨d,j,l,v,i,q,m,_⟩ := z
  exact ⟨s,W,fun _ => rfl,r,h.bounded,t,b,d,j,l,v,i,q,m⟩

namespace Panel
variable {F : Family} (G : Panel F)

def unary (n : ℕ) := List.replicate n true

def span (n : ℕ) := n + (G.writer.output (unary n)).length + F.size n + 1

def charge (n : ℕ) :=
  ((F.device n).length+8) * G.time (G.span n) + 3*F.size n

theorem span_poly : Poly id G.span := by
  have l : Poly id (fun n => (unary n).length) := by
    simp only [unary,List.length_replicate]
    exact self _
  exact (((self id).add (G.writer.bound.compose (a := unary) l)).add G.size).add (const _ 1)

theorem polynomial : Poly id G.charge := by
  have c : Poly id (fun n => (F.device n).length) :=
    G.size.mono (fun _ => Nat.le_add_left _ _)
  exact ((c.add (const _ 8)).mul (G.bound.compose (a := G.span) G.span_poly)).add
    ((const _ 3).mul G.size)

theorem same (v : Message) : G.writer.output v = G.writer.output (unary v.length) := by
  simp only [G.layout,unary,List.length_replicate]

theorem header (n : ℕ) :
    headOf (G.writer.output (unary n)) = unary (F.data n) ∧
    headOf (restOf (G.writer.output (unary n))) = unary (F.work n) ∧
    restOf (restOf (G.writer.output (unary n))) = G.tape n := by
  simp only [G.layout,unary,List.length_replicate,headOf,restOf,digits,unpack_pack,and_self]

/--
At the specified input length the printed circuit has the intended shape
and every indexed lookup returns the correct placed gate. The charge
covers setup, all lookups and circuit execution.
-/
structure Bounds (n : ℕ) : Prop where
  accepted : validate (G.tape n) = [true]
  shape : CanonicalCircuit.Validation.width (G.tape n) = F.data n + (n+F.work n) ∧
    CanonicalCircuit.Validation.count (G.tape n) = (F.device n).length
  inputs : (unary n).length ≤ G.span n ∧
    (G.writer.output (unary n)).length ≤ G.span n ∧
    (restOf (G.writer.output (unary n))).length ≤ G.span n ∧
    (G.tape n).length ≤ G.span n
  indexed : ∀ i (hi : i < (F.device n).length),
    (pack i (G.tape n)).length ≤ G.span n ∧
      FrontierCircuit.read _ (peek (Reader.fetch (pack i (G.tape n)))) = some (F.device n)[i]
  cost : ((F.device n).length+8) * G.time (G.span n) +
    (3*(F.data n+(n+F.work n))+(F.device n).length) ≤ G.charge n

theorem bounds (n : ℕ) : G.Bounds n := by
  obtain ⟨w,k,get⟩ := Reader.native (G.parsed n)
  refine ⟨?_,⟨w,k⟩,?_,?_,?_⟩
  · rw [validate,G.parsed]
    rfl
  · simp only [span,unary,G.layout,List.length_replicate,restOf,unpack_pack,pack_len]
    omega
  · intro i hi
    refine ⟨?_,get i hi⟩
    simp only [span,unary,G.layout,List.length_replicate,pack_len,Family.size]
    omega
  · unfold charge Family.size
    omega

end Panel
end
end OwfCommit.PrintedCircuit.Static
