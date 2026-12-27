import OwfCommit.Opening.TerminalCircuit.Marker
import OwfCommit.Opening.TerminalCircuit.Uniform
import OwfCommit.Circuits.Arithmetic.Emit

/-! An immutable framed request suffices for all invocations of the
reversible classical marker. The input width is itself polynomially
bounded and dominates the original security parameter. -/
namespace OwfCommit.TerminalCircuitRelease

open ClassicalInteraction
open StackProgramCode (Word)
open StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmPair (pack pair pack_len)
open WordAlgorithmScan (project prefixLen wrap)
open WordAlgorithmPredicate (natLt iteWord)
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine)
open VerifierInputList (Commands)
open HonestImplementationBits (len)
open GateStream (rawStep)
open TerminalCircuitArm (Arm Coord desc desc_length)
open TerminalCircuitUniform (Generated)
open TerminalCircuitMarker (Ready width data scratch size)
open VerifierInputWalk (Steps)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 2300

variable {X : Type} {r p : X → ℕ} {u : X → Word} (a : ∀ x, Arm (p x))

def header (v : Word) := (GraphWire.frame v).reverse

theorem generated (h : Fits r u) : Computes r u (fun x => header (u x)) :=
  let z := wrap h (identity _ _)
  z.seq (WordAlgorithmLength.reverse (fits_of_computes z h))

abbrev Point := Σ x, Coord (a x).q

def input (u : X → Word) (v : Point a) :=
  GateStream.unary (width (a v.1) (header (u v.1))) ++
    data (a v.1) (header (u v.1)) v.2

def scale (u : X → Word) (v : Point a) := width (a v.1) (header (u v.1))

theorem fit (h : Fits r u) (G : Generated r u a) : Fits (r ∘ Sigma.fst) (input a u) := by
  have q := fits_of_computes (plus h G.q (len h (generated h))) h
  have bound : Poly (r ∘ Sigma.fst) (scale a u) := by
    apply (Poly.restrict q Sigma.fst).mono
    intro v
    simp [digits,ones,scale,width]
  apply (bound.add (bound.add (const _ 1))).mono
  intro v
  simp only [input,VerifierInputField.unary_append,pack_len,
    TerminalCircuitMarker.data_length,scale]
  omega

theorem growth (L : ∀ x, r x ≤ (u x).length) : Poly (scale a u) (r ∘ Sigma.fst) := by
  apply (self _).mono
  intro v
  have := L v.1
  simp only [Function.comp_apply,scale,width,header,List.length_reverse,GraphWire.frame_length]
  omega

theorem issue (h : Fits r u) (G : Generated r u a) (L : ∀ x, r x ≤ (u x).length) :
    ∃ M : Machine, ∀ x, Ready (a x) M (header (u x)) := by
  have F := fit a h G
  have D : Computes (r ∘ Sigma.fst) (input a u) (pair (scale a u)
      (fun v => data (a v.1) (header (u v.1)) v.2)) :=
    (identity _ _).output fun _ => VerifierInputField.unary_append ..
  have T := D.seq (WordAlgorithmPair.tail (fits_of_computes D F))
  have R : Computes (r ∘ Sigma.fst) (input a u)
      (fun v => GraphWire.frame (u v.1) ++ (desc v.2).reverse) := by
    apply (T.seq (WordAlgorithmLength.reverse (fits_of_computes T F))).output
    intro v
    simp [data,header]
  obtain ⟨U,J⟩ := project F R
  have E := J.seq (WordAlgorithmLength.reverse (fits_of_computes J F))
  have C := G.mark Sigma.fst (fun v : Point a => v.2) F U
    (E.output fun _ => List.reverse_reverse _)
  obtain ⟨M,out⟩ := GateArithmeticEmit.release
    (Poly.raise F (growth a L)) (C.raise (growth a L))
  exact ⟨M,fun x i => out ⟨x,i⟩⟩

end
end OwfCommit.TerminalCircuitRelease
