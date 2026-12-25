import V19OutputProofLaw
import V19OutputProofPrep
import V19ReadProofRouting
import V19ReadProofWord

/-! Closure of materialized uniform samplers under a deterministic classical
map of the input and the observed payload. Timeouts, malformed gate words,
misplaced readout fields, and unset flags all remain `none`. -/
namespace OwfCommit.V19OutputProofMap
open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FairTapeMachine (WidthCode)
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine)
open V19UniformInverter (backend inputWord QuantumCode Readout PhysicalStep)
open V19PadProofInput (Uniform wire_eq)
open TwoPhaseCommitment (splitTape)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open V19GateStream (Block rawStep encodeStep)
open V19UniformInverter (runBlock blockWord)
open V19PadProofBasis (layout)
open V19ReadProofWord (ok)
open V19OutputProofTask (raw header Correct)
open V19OutputProofLaw (circuit)
open V19LengthProofRead (point)
open V19PadProofInput (Input sec wire data inputs)
open V19DecodeProofList (Commands)
open V19RoutineProofSequence (serial)

variable {a b v : ℕ → ℕ} {X : Type} {r h q o : X → ℕ} {u : X → Word}

theorem generate (M : Machine) (head : ∀ i, Bits (h i)) (W : ∀ i, List (PhysicalStep (q i)))
    (input : Fits r u) (H : Computes r u (digits h)) (Q : Computes r u (digits q))
    (O : Computes r u (digits o)) (A : Computes r u (fun i => List.ofFn (head i)))
    (C : Commands r u (fun i => (W i).map rawStep)) :
    Computes r u (fun i => V19GateStream.encode (circuit M (o i) (head i) (W i))) := by
  obtain ⟨N,T⟩ := V19ReadProofRouting.commands M input H Q O W C
  have first := V19OutputProofPrep.commands
    (q := q) (w := fun i => V19OutputProofFrame.work M (h i+q i)) head input H O N A
  have info : V19DecodeProofBlock.Fields r u (fun i => circuit M (o i) (head i) (W i)) := by
    refine ⟨N,?_,literal input (serial encodeStep []),literal input (serial encodeStep [])⟩
    simp only [circuit,V19GateStream.Block.raw,List.map_append]
    simp only [List.map_append] at T
    exact V19RoutineProofList.concatenate input first T
  exact info.bytes input

theorem call (P : QuantumCode a) (B : WidthCode b) (V : WidthCode v) (M : Machine) :
    ∃ Q : QuantumCode a, ∀ n x, point Q n (v n) x =
      match P.parsed n x with
      | some d => if P.layout.Fits (b n) d.qubits then runBlock .chronological layout (v n)
          (circuit M (v n+1) (header (a := a) n x) (blockWord P.mode d))
        else PMF.pure none
      | none => PMF.pure none := by
  obtain ⟨input,N,Xc⟩ := inputs P.inputPolynomial
  obtain ⟨D,Qb,C,Y,valid⟩ := V19ReadProofWord.generate P B (fun i : Input a => i.2) input N Xc
  let hdr := fun i : Input a => header (a := a) i.1 i.2
  have H : Computes (@sec a) wire (fun i => List.ofFn (hdr i)) :=
    (identity _ _).output fun _ => (V19OutputProofTask.header_eq _ _).symm
  have size := V19HonestProofBits.width input H
  let W := fun i => blockWord P.mode (D i)
  let K := fun i : Input a => circuit M (v i.1+1) (hdr i) (W i)
  have O := plus input (V19RoutineProofWidth.invoke V input N) (number input 1)
  have good := generate M hdr W input size Qb O H C
  have out := byBit input Y good (literal input [])
  obtain ⟨G,exec⟩ := machine out (fits_of_computes out input)
  let Q : QuantumCode a := ⟨G,layout,.chronological,P.inputPolynomial⟩
  refine ⟨Q,fun n x => ?_⟩
  let i : Input a := ⟨n,x⟩
  obtain ⟨z,run,bytes⟩ := exec i
  change Q.machine.run n (inputWord n x) = some z at run
  change z.output = if ok P n (b n) x then V19GateStream.encode (K i) else [] at bytes
  cases hy : ok P n (b n) x with
  | true =>
    obtain ⟨parsed,fit⟩ := valid i hy
    have read : Q.parsed n x = some (K i) :=
      Q.parsed_of_output _ _ run (by rw [bytes,ite_eq_left hy,V19GateStream.decode_encode])
    rw [point,read,parsed]
    exact (ite_eq_left fit).symm
  | false =>
    have read : Q.parsed n x = none := by
      rw [QuantumCode.parsed,run,Option.bind_some,V19GateStream.decodeMetered_fst,bytes,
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
  obtain ⟨M,correct⟩ := V19OutputProofTask.controller f A B P.layout uniform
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
      exact V19OutputProofLaw.law M f P.layout correct n x fit _
    · simp [runBlock,fit,PMF.pure_map]

end
end OwfCommit.V19OutputProofMap

