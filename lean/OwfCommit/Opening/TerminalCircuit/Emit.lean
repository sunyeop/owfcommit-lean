import OwfCommit.Opening.TerminalCircuit.Release
import OwfCommit.Opening.TerminalCircuit.Local
import OwfCommit.Circuits.Wiring.LayoutSizes
import OwfCommit.Simulation.Randomness.InitCommands

/-! Uniform command generation and basis readout of the controlled
local experiment. No additional size bounds are needed for the marker. -/
namespace OwfCommit.TerminalCircuitEmit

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

open CircuitWiringLayoutMap (Located stop skip use emit)
open VerifierInputBlock (Fields typed)
open ReversibleOWF (qubits compileAtWidth)
open TerminalCircuitLocal (Test test flagsOf space room)
open WordAlgorithmList (concatenate)
open TerminalCircuitPack (read desc_index)
open CoherentSimulationShape (of_bits)
open WordAlgorithmSlice (take drop)
open TerminalCircuitRelease (header generated)
open TerminalCircuitMarker (plan plan_width plan_span)

variable {X : Type} {r p q : X → ℕ} {u : X → Word} {a : ∀ x, Arm (p x)}

structure Writes {p : X → ℕ} (r : X → ℕ) (u : X → Word) (T : ∀ i, Test (p i)) : Prop where
  width : Computes r u (digits fun i => (T i).q)
  prepare : Commands r u (fun i => (T i).prepare.map rawStep)
  read : Commands r u (fun i => (T i).read.map rawStep)
  observe : ∀ {Y : Type} (s : Y → X) {w : Y → Word} (j : ∀ y, Coord (T (s y)).q),
    Fits (r ∘ s) w → Computes (r ∘ s) w (u ∘ s) → Computes (r ∘ s) w (fun y => desc (j y)) →
    Computes (r ∘ s) w (fun y => (T (s y)).label (j y)) ∧
    Computes (r ∘ s) w (fun y => [(T (s y)).accept (j y)])

theorem lifted (le : ∀ i, p i ≤ q i) (w : ∀ i, Steps (p i))
    (h : Fits r u) (P : Computes r u (digits p)) (Q : Computes r u (digits q))
    (W : Commands r u (fun i => (w i).map rawStep)) :
    Commands r u (fun i => (TerminalCircuitPack.lift (le i) (w i)).map rawStep) :=
  emit (f := fun i => .use (p i) .stop) (fun _ => rfl) le w h P Q (use P stop) W

theorem leading (le : ∀ i, p i ≤ q i) (j : ∀ i, Coord (q i))
    (h : Fits r u) (P : Computes r u (digits p)) (J : Computes r u (fun i => desc (j i))) :
    Computes r u (fun i => desc (read (p i) (j i))) := by
  apply (take h J P).output
  intro i
  exact (desc_index (by simp [le i])).symm

variable (M : Machine)

local notation "N" => fun i => width (a i) (header (u i))
local notation "Q" => fun i => size (a i) M (header (u i))
local notation "T" => fun i => test (a i) M (header (u i))

theorem work {n : X → ℕ} (h : Fits r u) (A : Computes r u (digits n)) :
    Computes r u (digits fun i => scratch M (n i)) := by
  have one := number h 1
  have time := GateArithmeticEmit.clock h A M
  have cap := plus h (plus h (times h (number h 2) A) one) time
  exact times h (plus h time one) (GateArithmeticCoord.wires h cap M.program)

theorem report (h : Fits r u) (G : Generated r u a)
    {Y : Type} (s : Y → X) {w : Y → Word} (j : ∀ y, Coord ((Q) (s y)))
    (F : Fits (r ∘ s) w) (U : Computes (r ∘ s) w (u ∘ s))
    (J : Computes (r ∘ s) w (fun y => desc (j y))) :
    Computes (r ∘ s) w (fun y => ((T) (s y)).label (j y)) ∧
    Computes (r ∘ s) w (fun y => [((T) (s y)).accept (j y)]) := by
  have D := U.seq ((plus h G.q G.spare).restrict s)
  let b y := read ((a (s y)).q+(a (s y)).spare) (j y)
  have B := leading (fun y => room (a (s y)) M (header (u (s y)))) j F D J
  refine ⟨G.label s b F U B,G.accept s b (fun y =>
    flagsOf (a (s y)) M (header (u (s y))) (j y)) F U B ?_⟩
  have H := len h (generated h)
  have K := U.seq ((plus h H (work M h (plus h G.q H))).restrict s)
  apply (take F (drop F (drop F J D) K) (U.seq (G.flags.restrict s))).output
  intro y
  symm
  apply of_bits
  simp only [List.length_take,List.length_drop,desc_length,TerminalCircuitMarker.size,width]
  omega

theorem write (h : Fits r u) (G : Generated r u a) : Writes r u T := by
  have H := generated h
  have A : Computes r u (digits N) := plus h G.q (len h H)
  have S := work M h A
  have one := number h 1
  have C := plus h (plus h (plus h (len h H) S) G.flags) one
  have D := plus h G.q G.spare
  have Z : Computes r u (digits Q) := plus h D C
  have R : Fields r u (fun i =>
      ⟨qubits M ((N) i) (a i).flags,compileAtWidth M ((N) i) (a i).flags,[],[]⟩) :=
    typed h (GateArithmeticNative.generate h A G.flags M) (fun _ => GateStream.decode_encode _)
  have pos : Located r u (fun i => plan (a i) M (header (u i))) :=
    use G.q (skip G.spare (use C stop))
  have E := emit (fun i => plan_width (a i) M (header (u i)))
    (fun i => plan_span (a i) M (header (u i)))
    (fun i => compileAtWidth M ((N) i) (a i).flags) h R.qubits Z pos R.forward
  have F := lifted (fun i => space (a i) M (header (u i))) (fun i => (a i).full) h G.q Z G.full
  have J := SimulatorCoinsInitCommands.commands h Z D H (number h 0)
  have U := lifted (fun i => room (a i) M (header (u i))) (fun i => (a i).turn) h D Z G.turn
  refine ⟨Z,?_,lifted (fun i => room (a i) M (header (u i))) (fun i => (a i).read)
    h D Z G.read,fun {_} s {_} j => report M h G s j⟩
  simp only [test,TerminalCircuitLocal.prepare,List.map_append]
  exact concatenate h (concatenate h (concatenate h F J) E) U

end
end OwfCommit.TerminalCircuitEmit
