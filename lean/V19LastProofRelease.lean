import V19LastProofMarker
import V19LastProofUniform
import V19CircuitProofEmit

/-! An immutable framed request suffices for all invocations of the
reversible classical marker. The input width is itself polynomially
bounded and dominates the original security parameter. -/
namespace OwfCommit.V19LastProofRelease

open ClassicalInteraction
open V19StackProofCode (Word)
open V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofMul
open V19RoutineProofFlush (fits_of_computes)
open V19RoutineProofPair (pack pair pack_len)
open V19RoutineProofScan (project prefixLen wrap)
open V19RoutineProofPredicate (natLt iteWord)
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine)
open V19DecodeProofList (Commands)
open V19HonestProofBits (len)
open V19GateStream (rawStep)
open V19LastProofArm (Arm Coord desc desc_length)
open V19LastProofUniform (Generated)
open V19LastProofMarker (Ready width data scratch size)
open V19DecodeProofWalk (Steps)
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
  z.seq (V19RoutineProofLength.reverse (fits_of_computes z h))

abbrev Point := Σ x, Coord (a x).q

def input (u : X → Word) (v : Point a) :=
  V19GateStream.unary (width (a v.1) (header (u v.1))) ++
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
  simp only [input,V19DecodeProofField.unary_append,pack_len,
    V19LastProofMarker.data_length,scale]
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
    (identity _ _).output fun _ => V19DecodeProofField.unary_append ..
  have T := D.seq (V19RoutineProofPair.tail (fits_of_computes D F))
  have R : Computes (r ∘ Sigma.fst) (input a u)
      (fun v => GraphWire.frame (u v.1) ++ (desc v.2).reverse) := by
    apply (T.seq (V19RoutineProofLength.reverse (fits_of_computes T F))).output
    intro v
    simp [data,header]
  obtain ⟨U,J⟩ := project F R
  have E := J.seq (V19RoutineProofLength.reverse (fits_of_computes J F))
  have C := G.mark Sigma.fst (fun v : Point a => v.2) F U
    (E.output fun _ => List.reverse_reverse _)
  obtain ⟨M,out⟩ := V19CircuitProofEmit.release
    (Poly.raise F (growth a L)) (C.raise (growth a L))
  exact ⟨M,fun x i => out ⟨x,i⟩⟩

end
end OwfCommit.V19LastProofRelease
