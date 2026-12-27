import OwfCommit.Hashing.TargetReduction.Arithmetic
import OwfCommit.OneWayness.Normalization.Compose
import OwfCommit.Hashing.LengthPreserving.Read

/-! Classical input preprocessing and independent output widths for quantum programs. A postprocessor for one generated circuit suffices even in the presence of arbitrary nested fair tapes. -/
namespace OwfCommit.TargetReductionTransport

open StackProgramCompose WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmGrowth NormalizationInput
open FairTapeMachine (WidthCode Code)
open UniformInverter (QuantumCode backend inputWord)
open PooledInverterSynthesis (Polynomial)
open LengthPreservingHashRead (observe point)
open TwoPhaseCommitment (splitTape)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {a b d e v w : ℕ → ℕ} {F : Transform d e}

theorem call (hd : Polynomial d) (A : Uniform F) (Q : QuantumCode e) :
    ∃ R : QuantumCode d, ∀ n v x, point R n v x = point Q n v (F n x) := by
  obtain ⟨input,N,V⟩ := inputs hd
  have B := A (y := fun x : Input d => x.2) input N V
  have S := (WordAlgorithmTotal.machine input Q.machine (packet input N B) N).2.1
  obtain ⟨M,exec⟩ := machine S (fits_of_computes S input)
  let R : QuantumCode d := ⟨M,Q.layout,Q.mode,hd⟩
  refine ⟨R,fun n v x => ?_⟩
  obtain ⟨a,ok,res⟩ := exec ⟨n,x⟩
  have parse : R.parsed n x = Q.parsed n (F n x) := by
    change R.machine.run n (inputWord n x) = some a at ok
    change a.output = WordAlgorithmTotal.output (Q.machine.run n (inputWord n (F n x))) at res
    rw [QuantumCode.parsed,ok,QuantumCode.parsed]
    simp only [Option.bind_some,res]
    cases Q.machine.run n (inputWord n (F n x)) <;> rfl
  rw [point,parse,point]

theorem before (hd : Polynomial d) (A : Uniform F) (P : Code backend e) :
    ∃ R : Code backend d, ∀ n v x, observe R n v x = observe P n v (F n x) := by
  induction P generalizing d with
  | call Q =>
    obtain ⟨R,h⟩ := call hd A Q
    exact ⟨.call R,h⟩
  | fair _ hw W P ih =>
    have h := Poly.add (show Poly id d from hd) (show Poly id _ from hw)
    obtain ⟨R,ok⟩ := ih h (NormalizationCompose.suffix A W)
    refine ⟨.fair hd hw W R,fun n v x => ?_⟩
    rw [observe,observe]
    apply congrArg (PMF.bind _)
    funext t
    rw [ok,NormalizationCompose.keep,split_append]

abbrev Function2 (a b v : ℕ → ℕ) := ∀ n, Bits (a n) → Bits (b n) → Bits (v n)

def Routine (f : Function2 a b v) :=
  Uniform (d := fun n => a n + b n) (e := v)
    (fun n x => let p := splitTape (a n) (b n) x; f n p.1 p.2)

def MapCall : Prop :=
  ∀ {a b v : ℕ → ℕ} (P : QuantumCode a) (_ : WidthCode a) (_ : WidthCode b)
    (_ : WidthCode v) (f : Function2 a b v), Routine f →
      ∃ Q : QuantumCode a, ∀ n x, point Q n (v n) x = (point P n (b n) x).map (Option.map (f n x))

theorem tail (f : Function2 a b v) (B : WidthCode b) (W : WidthCode w) (h : Routine f) :
    Routine (a := fun n => a n + w n) (b := b) (v := v)
      (fun n x y => f n (splitTape (a n) (w n) x).1 y) := by
  intro X r n u z input N Z
  let p := fun x => splitTape (a (n x)+w (n x)) (b (n x)) (z x)
  let l := fun x => (splitTape (a (n x)) (w (n x)) (p x).1).1
  obtain ⟨Y,R⟩ := pieces (a := fun x => a (n x)+w (n x)) (v := z) input
    (WordAlgorithmWidth.invoke B input N) Z
  have U := (pieces (a := fun x => a (n x)) (v := fun x => (p x).1) input
    (WordAlgorithmWidth.invoke W input N) Y).1
  let q := fun x => FairTapeMachine.append (l x) (p x).2
  have H : Computes r u (fun x => List.ofFn (q x)) :=
    (GateArithmeticPacket.cat input U R).output fun _ => (FairTapeMachine.append_cells ..).symm
  apply (h (y := q) input N H).output
  intro x
  simp only [q,split_append]
  rfl

theorem after (mc : MapCall) (P : Code backend a) (A : WidthCode a) (B : WidthCode b)
    (V : WidthCode v) (f : Function2 a b v) (h : Routine f) :
    ∃ Q : Code backend a, ∀ n x,
      observe Q n (v n) x = (observe P n (b n) x).map (Option.map (f n x)) := by
  induction P with
  | call R =>
    obtain ⟨S,ok⟩ := mc R A B V f h
    exact ⟨.call S,ok⟩
  | @fair a w ha hw W P ih =>
    obtain ⟨R,ok⟩ := ih (TargetReductionArithmetic.add A W)
      (fun n x y => f n (splitTape (a n) (w n) x).1 y) (tail f B W h)
    refine ⟨.fair ha hw W R,fun n x => ?_⟩
    rw [observe,observe,PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext t
    rw [ok,split_append]

end
end OwfCommit.TargetReductionTransport
