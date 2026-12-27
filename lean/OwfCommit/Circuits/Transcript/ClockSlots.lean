import OwfCommit.Circuits.Transcript.Clock
import OwfCommit.Circuits.Transcript.SlotsNetwork

/-!
# Cost of the actual NAND readout on the enlarged simulator

The input contains the two unary parameters and the measured bank.
The generator, all NAND sites and two output passes are charged on
every possible bank value, including those outside the real support.
The string returned by the circuit is the canonical transcript encoding.
-/
namespace OwfCommit.TranscriptCircuit.SlotsDecoder

open ArgumentReduction
open CircuitSimulator (Algorithm)
open CircuitBoolean (Layout)
open TranscriptBuffer (Processor encode)
open WordAlgorithmGrowth (Poly self const)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)
  (c k : ℕ) {H : Processor} (A : SlotsDecoder H)

def charge (n B : ℕ) :=
  let t := slotsWidth n B
  t + A.writer.fuel t + (A.layout t).wireCount + 2*((A.layout t).capacity+1)

theorem output_length (n B : ℕ) (a : Fin (2^((n+1)^2*(B+2)))) :
    (encode (A.read n B a)).length ≤ (A.layout (slotsWidth n B)).capacity := by
  rw [A.read_eq,← A.output]
  have le (w : Message) : (w.dropWhile (fun b => !b)).length ≤ w.length := by
    induction w with
    | nil => exact le_rfl
    | cons b w ih =>
      cases b
      · exact ih.trans (Nat.le_succ _)
      · exact le_rfl
  unfold CircuitNP.decode
  rw [List.length_reverse,List.length_drop]
  apply Nat.sub_le_iff_le_add.mpr
  apply (le _).trans
  rw [List.length_reverse,Layout.run,List.length_ofFn]

theorem count (n B : ℕ) (a : Fin (2^((n+1)^2*(B+2)))) :
    let t := slotsWidth n B
    (slotsInput n B a).length + A.writer.fuel t + (A.layout t).wireCount +
      ((A.layout t).capacity+1) + (encode (A.read n B a)).length ≤ A.charge n B := by
  have out := A.output_length n B a
  simp only [slotsInput_length,charge]
  omega

theorem charge_le (n B : ℕ) :
    A.charge n B ≤ slotsWidth n B + 4 * A.writer.fuel (slotsWidth n B) := by
  have t := A.size_le (slotsWidth n B)
  have cap : (A.layout (slotsWidth n B)).capacity + 1 ≤
      (A.layout (slotsWidth n B)).encode.length := by
    rw [Layout.encode,WordAlgorithmPair.pack_len]
    omega
  simp only [charge]
  omega

theorem charge_poly {X : Type} {r n B : X → ℕ} (N : Poly r n) (P : Poly r B) :
    Poly r (fun x => A.charge (n x) (B x)) := by
  have raw := ((N.add (const r 1)).pow 2).mul (P.add (const r 2))
  have width : Poly r (fun x => slotsWidth (n x) (B x)) :=
    N.add ((P.add (raw.add (const r 1))).add (const r 1))
  exact (width.add ((const r 4).mul (width.fuel A.writer))).mono fun _ => A.charge_le _ _

theorem charge_bound : ∃ a b : ℕ, ∀ n B, A.charge n B ≤ a*(n+B+1)^b := by
  let r : ℕ × ℕ → ℕ := fun i => i.1+i.2
  have n : Poly r Prod.fst := (self r).mono fun _ => Nat.le_add_right _ _
  have B : Poly r Prod.snd := (self r).mono fun _ => Nat.le_add_left _ _
  obtain ⟨a,b,h⟩ := A.charge_poly n B
  exact ⟨a,b,fun n B => h (n,B)⟩

theorem source_bound :
    ∃ a b : ℕ, ∀ n x d, A.charge n (capacity c k (originalSize D n x d)) ≤
      a*(SourceSimulator.inputSize n x d)^b :=
  postprocessing_poly D c k A.charge A.charge_bound

theorem polynomial {V : Type} (F : V → Algorithm) :
    SourceSimulator.Polynomial F (extraClock D c k A.charge) :=
  extra_algorithm D c k A.charge F A.charge_bound

/-- One polynomial for every measured value of the bank. The final
term uses the length of the particular transcript that was produced. -/
theorem execution_bound (G : Algorithm) :
    ∃ u v : ℕ, ∀ n x d,
      let B := capacity c k (originalSize D n x d)
      let t := slotsWidth n B
      ∀ y : Fin (2^((n+1)^2*(B+2))),
        enlargedClock D c k G n x d +
          ((slotsInput n B y).length + A.writer.fuel t + (A.layout t).wireCount +
            ((A.layout t).capacity+1) + (encode (A.read n B y)).length) ≤
          u*(SourceSimulator.inputSize n x d)^v := by
  obtain ⟨u,v,h⟩ := polynomial D c k A (fun _ : Unit => G) ()
  refine ⟨u,v,fun n x d y => ?_⟩
  exact (Nat.add_le_add_left (A.count n (capacity c k (originalSize D n x d)) y) _).trans
    (h n x d)

/-- The compiled description can carry its own allocation constants,
simulator, transcript processor and readout layout. They remain fixed
as the statement, private dimension and measurement outcome vary. -/
theorem programs {V S : Type} {processor : S → Processor} (F : V → S)
    (alg : S → Algorithm) (a b : S → ℕ) (decoder : ∀ s, SlotsDecoder (processor s)) :
    SourceSimulator.Polynomial F
      (fun s => extraClock D (a s) (b s) (decoder s).charge (alg s)) :=
  fun v => polynomial D (a (F v)) (b (F v)) (decoder (F v)) (alg ∘ F) v

end
end OwfCommit.TranscriptCircuit.SlotsDecoder
