import OwfCommit.Circuits.OutputMap.Map
import OwfCommit.Simulation.VerifierInput.Walk

/-! Compile a classical report on all measured wires of a sampler. The
uniform output processor receives the public scale and a framed copy of
the original input. It may set or clear the success bit independently of
the old wires. The raw sample is retained throughout the computation. -/
namespace OwfCommit.CircuitReadoutCodeBlock

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open UniformWordMachine (Machine)
open UniformInverter (inputWord born runBlock blockWord)
open FiniteGateSet (basis)
open NormalizationBasis (layout)
open SamplerOutputLaw (circuit)
open GateStream (Block rawStep)
open VerifierInputWalk (Steps)
open VerifierInputList (Commands)

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

def output {v : ℕ} (z : Option (Bits v)) : Bits (v+1) :=
  Fin.cons z.isSome (z.getD (fun _ => false))

theorem output_bytes {v : ℕ} (z : Option (Bits v)) :
    List.ofFn (output z) = z.isSome :: List.ofFn (z.getD (fun _ => false)) := by
  simp only [output,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]

section Physical

open SamplerOutputFrame (frame source processor work)
open SamplerOutputBorn (prepare)
open CircuitWiring (rename)

/-- The processor is checked for every possible measured row. The
emitted circuit has exactly its pushforward distribution, including the
probability of failure. -/
theorem law {h q v : ℕ} (M : Machine) (head : Bits h) (W : Steps q)
    (report : Bits q → Option (Bits v))
    (correct : ∀ y, Outputs M (h+q) (inputWord (h+q) (Fin.append head y))
      (List.ofFn (output (report y)))) :
    runBlock .chronological layout v (circuit M (v+1) head W) =
      (born W).map (fun i => report ((basis q).symm i)) := by
  let m := h+q
  let o := v+1
  let w := work M m
  let e := source h q w o
  let F := fun y : Bits q => frame w (Fin.append head y) (fun _ : Fin o => false)
  let G := fun y : Bits q => frame w (Fin.append head y) (output (report y))
  have fi : ∀ y, F y ∘ e = y := fun y => SamplerOutputFrame.inside head _ y
  have fo : ∀ y z j, j ∉ Set.range e → F y j = F z j :=
    fun y z => SamplerOutputFrame.outside head _ y z
  have gi : ∀ y, G y ∘ e = y := fun y => SamplerOutputFrame.inside head _ y
  have transform := SamplerOutputBorn.law e F G fi fo gi W (processor M m o)
    (fun y z => SamplerOutputFrame.action M (Fin.append head y) (output (report y)) (correct y) z)
  have fits : layout.Fits v (circuit M o head W).qubits := SamplerOutputFrame.fitted
  rw [runBlock,ite_eq_left fits]
  simp only [circuit,blockWord,List.append_nil]
  change (born (prepare (F (fun _ => false)) ++
    (rename e W ++ processor M m o))).map (layout.read v _) = _
  rw [transform,PMF.map_comp]
  apply congrArg (fun g => (born W).map g)
  funext i
  obtain ⟨y,rfl⟩ := (basis q).surjective i
  simp only [Function.comp_apply,CircuitWiringInsert.insert_basis,Equiv.symm_apply_apply]
  change layout.read v (SamplerOutputFrame.size m w (v+1))
      (basis _ (frame w (Fin.append head y) (output (report y)))) = report y
  rw [output,SamplerOutputFrame.read]
  cases report y <;> rfl

end Physical

variable {X : Type} {r q v : X → ℕ} {u : X → Word}

/-- The report routine can operate on any indexed family of inputs for
which the public scale, original argument and raw bits can be recovered. -/
def Uniform (r : X → ℕ) (u : X → Word)
    (report : ∀ x, Bits (q x) → Option (Bits (v x))) : Prop :=
  ∀ {Y : Type} {s : Y → ℕ} {z : Y → Word} (p : Y → X) (y : ∀ i, Bits (q (p i))),
    Fits s z → Computes s z (digits fun i => r (p i)) → Computes s z (fun i => u (p i)) →
    Computes s z (fun i => List.ofFn (y i)) →
    Computes s z (fun i => (report (p i) (y i)).isSome ::
      List.ofFn ((report (p i) (y i)).getD (fun _ => false)))

def packet (a : ℕ) (x : Word) := pack a (GraphWire.frame x)

def header (a : ℕ) (x : Word) :=
  CoherentSimulationShape.bits (packet a x).length (packet a x)

theorem header_eq (a : ℕ) (x : Word) : List.ofFn (header a x) = packet a x :=
  CoherentSimulationShape.of_bits rfl

theorem row_eq {k : ℕ} (a : ℕ) (x : Word) (y : Bits k) :
    List.ofFn (Fin.append (header a x) y) = pack a (GraphWire.frame x ++ List.ofFn y) := by
  rw [List.ofFn_fin_append,header_eq]
  simp only [packet,pack,List.append_assoc,List.cons_append]

/-- One finite program serves every input and every branch. Its clock
is a polynomial in the width of the packed row, not a per-input choice. -/
theorem controller (report : ∀ x, Bits (q x) → Option (Bits (v x)))
    (uniform : Uniform r u report) :
    ∃ M : Machine, ∀ x y,
      let m := (packet (r x) (u x)).length + q x
      Outputs M m (inputWord m (Fin.append (header (r x) (u x)) y))
        (List.ofFn (output (report x y))) := by
  let Y := Σ x, Bits (q x)
  let p := fun i : Y => i.1
  let y := fun i : Y => i.2
  let s := fun i : Y => (packet (r (p i)) (u (p i))).length + q (p i)
  let row := fun i : Y => Fin.append (header (r (p i)) (u (p i))) (y i)
  let z := fun i : Y => inputWord (s i) (row i)
  let suffix := fun i : Y => GraphWire.frame (u (p i)) ++ List.ofFn (y i)
  have fit : Fits s (fun i => List.ofFn (row i)) :=
    (self s).mono (fun _ => List.length_ofFn.le)
  have init := bounded (self s) fit
  have eq : pair s (fun i => List.ofFn (row i)) = z :=
    funext fun i => (NormalizationInput.wire_eq _ _).symm
  have input : Fits s z := eq ▸ init
  have root : Computes s z (pair (fun i => r (p i)) suffix) :=
    ((WordAlgorithmPair.tail init).change (congrFun eq)).output (fun _ => row_eq ..)
  have budget := fits_of_computes root input
  have R := root.seq (WordAlgorithmPair.head budget)
  have tail := root.seq (WordAlgorithmPair.tail budget)
  obtain ⟨U,A⟩ := WordAlgorithmScan.project (v := fun i => u (p i))
    (w := fun i => List.ofFn (y i)) input tail
  have done : Computes s z (fun i => List.ofFn (output (report (p i) (y i)))) :=
    (uniform p y input R U A).output (fun _ => (output_bytes _).symm)
  obtain ⟨M,ok⟩ := machine done (fits_of_computes done input)
  exact ⟨M,fun x b => ok ⟨x,b⟩⟩

/-- Emit the physical circuit on the original input and measure its
leading flag and payload. No matching or zero phase is needed. -/
theorem generate (W : ∀ x, Steps (q x)) (report : ∀ x, Bits (q x) → Option (Bits (v x)))
    (input : Fits r u) (R : Computes r u (digits r)) (Q : Computes r u (digits q))
    (V : Computes r u (digits v)) (C : Commands r u (fun x => (W x).map rawStep))
    (uniform : Uniform r u report) :
    ∃ L : X → Block, Computes r u (fun x => GateStream.encode (L x)) ∧
      ∀ x, (L x).matchPhase = [] ∧ (L x).zeroPhase = [] ∧ layout.Fits (v x) (L x).qubits ∧
        runBlock .chronological layout (v x) (L x) =
          (born (W x)).map (fun i => report x ((basis _).symm i)) := by
  obtain ⟨M,correct⟩ := controller report uniform
  let H := fun x => header (r x) (u x)
  have bytes : Computes r u (fun x => List.ofFn (H x)) :=
    (WordAlgorithmPair.mk input R (WordAlgorithmScan.wrap input (identity _ u))).output
      (fun _ => (header_eq _ _).symm)
  have lengths := HonestImplementationBits.width input bytes
  have O := plus input V (number input 1)
  exact ⟨fun x => circuit M (v x+1) (H x) (W x),
    SamplerOutputMap.generate M H W input lengths Q O bytes C,
    fun x => ⟨rfl,rfl,SamplerOutputFrame.fitted,law M (H x) (W x) (report x) (correct x)⟩⟩

end
end OwfCommit.CircuitReadoutCodeBlock
