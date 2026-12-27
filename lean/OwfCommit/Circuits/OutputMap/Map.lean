import OwfCommit.Circuits.OutputMap.Law
import OwfCommit.Circuits.OutputMap.Prep
import OwfCommit.Machines.InstructionReading.Routing
import OwfCommit.Machines.InstructionReading.Word

/-! Closure of materialized uniform samplers under a deterministic classical
map of the input and the observed payload. Timeouts, malformed gate words,
misplaced readout fields, and unset flags all remain `none`. -/
namespace OwfCommit.SamplerOutputMap
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open FairTapeMachine (WidthCode)
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine)
open UniformInverter (backend inputWord QuantumCode Readout PhysicalStep)
open NormalizationInput (Uniform wire_eq)
open TwoPhaseCommitment (splitTape)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open GateStream (Block rawStep encodeStep)
open UniformInverter (runBlock blockWord)
open NormalizationBasis (layout)
open InstructionReaderWord (ok)
open SamplerOutputTask (raw header Correct)
open SamplerOutputLaw (circuit)
open LengthPreservingHashRead (point)
open NormalizationInput (Input sec wire data inputs)
open VerifierInputList (Commands)
open WordAlgorithmSequence (serial)

variable {a b v : ℕ → ℕ} {X : Type} {r h q o : X → ℕ} {u : X → Word}

theorem generate (M : Machine) (head : ∀ i, Bits (h i)) (W : ∀ i, List (PhysicalStep (q i)))
    (input : Fits r u) (H : Computes r u (digits h)) (Q : Computes r u (digits q))
    (O : Computes r u (digits o)) (A : Computes r u (fun i => List.ofFn (head i)))
    (C : Commands r u (fun i => (W i).map rawStep)) :
    Computes r u (fun i => GateStream.encode (circuit M (o i) (head i) (W i))) := by
  obtain ⟨N,T⟩ := InstructionReaderRouting.commands M input H Q O W C
  have first := SamplerOutputPrep.commands
    (q := q) (w := fun i => SamplerOutputFrame.work M (h i+q i)) head input H O N A
  have info : VerifierInputBlock.Fields r u (fun i => circuit M (o i) (head i) (W i)) := by
    refine ⟨N,?_,literal input (serial encodeStep []),literal input (serial encodeStep [])⟩
    simp only [circuit,GateStream.Block.raw,List.map_append]
    simp only [List.map_append] at T
    exact WordAlgorithmList.concatenate input first T
  exact info.bytes input

theorem call (P : QuantumCode a) (B : WidthCode b) (V : WidthCode v) (M : Machine) :
    ∃ Q : QuantumCode a, ∀ n x, point Q n (v n) x =
      match P.parsed n x with
      | some d => if P.layout.Fits (b n) d.qubits then runBlock .chronological layout (v n)
          (circuit M (v n+1) (header (a := a) n x) (blockWord P.mode d))
        else PMF.pure none
      | none => PMF.pure none := by
  obtain ⟨input,N,Xc⟩ := inputs P.inputPolynomial
  obtain ⟨D,Qb,C,Y,valid⟩ := InstructionReaderWord.generate P B (fun i : Input a => i.2) input N Xc
  let hdr := fun i : Input a => header (a := a) i.1 i.2
  have H : Computes (@sec a) wire (fun i => List.ofFn (hdr i)) :=
    (identity _ _).output fun _ => (SamplerOutputTask.header_eq _ _).symm
  have size := HonestImplementationBits.width input H
  let W := fun i => blockWord P.mode (D i)
  let K := fun i : Input a => circuit M (v i.1+1) (hdr i) (W i)
  have O := plus input (WordAlgorithmWidth.invoke V input N) (number input 1)
  have good := generate M hdr W input size Qb O H C
  have out := byBit input Y good (literal input [])
  obtain ⟨G,exec⟩ := machine out (fits_of_computes out input)
  let Q : QuantumCode a := ⟨G,layout,.chronological,P.inputPolynomial⟩
  refine ⟨Q,fun n x => ?_⟩
  let i : Input a := ⟨n,x⟩
  obtain ⟨z,run,bytes⟩ := exec i
  change Q.machine.run n (inputWord n x) = some z at run
  change z.output = if ok P n (b n) x then GateStream.encode (K i) else [] at bytes
  cases hy : ok P n (b n) x with
  | true =>
    obtain ⟨parsed,fit⟩ := valid i hy
    have read : Q.parsed n x = some (K i) :=
      Q.parsed_of_output _ _ run (by rw [bytes,ite_eq_left hy,GateStream.decode_encode])
    rw [point,read,parsed]
    exact (ite_eq_left fit).symm
  | false =>
    have read : Q.parsed n x = none := by
      rw [QuantumCode.parsed,run,Option.bind_some,GateStream.decodeMetered_fst,bytes,
        ite_eq_right (by simp [hy])]
      rfl
    rw [point,read]
    unfold ok at hy
    cases h : P.parsed n x with
    | none => rfl
    | some d =>
      have no : ¬ P.layout.Fits (b n) d.qubits := by
        intro fit
        simp [h,fit] at hy
      exact (ite_eq_right no).symm

/-- A total map on payloads preserves the original success flag. -/
theorem map (P : QuantumCode a) (A : WidthCode a) (B : WidthCode b) (V : WidthCode v)
    (f : ∀ n, Bits (a n) → Bits (b n) → Bits (v n))
    (uniform : Uniform (d := fun n => a n+b n) (e := v)
      (fun n (x : Bits (a n+b n)) => let p := splitTape _ _ x; f n p.1 p.2)) :
    ∃ Q : QuantumCode a, ∀ n x, point Q n (v n) x =
      (point P n (b n) x).map (Option.map (f n x)) := by
  obtain ⟨M,correct⟩ := SamplerOutputTask.controller f A B P.layout uniform
  obtain ⟨Q,run⟩ := call P B V M
  refine ⟨Q,fun n x => ?_⟩
  rw [run,point]
  cases P.parsed n x with
  | none => simp [PMF.pure_map]
  | some d =>
    dsimp only
    by_cases fit : P.layout.Fits (b n) d.qubits
    · rw [ite_eq_left fit]
      conv_rhs => rw [runBlock,ite_eq_left fit]
      exact SamplerOutputLaw.law M f P.layout correct n x fit _
    · simp [runBlock,fit,PMF.pure_map]

end
end OwfCommit.SamplerOutputMap
