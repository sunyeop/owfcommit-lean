import OwfCommit.Circuits.Embedding.BasisLaw

/-!
# Implementing a static basis-input family with a finite program

The program uses the input image to prepare a basis state with X gates, then
appends the public gate list. The readout is checked against the data width
before adding the extra wires, so an invalid readout remains invalid.
-/
namespace OwfCommit.CircuitBasis.Family

open UniformWordMachine (Machine)
open UniformInverter (Readout backend QuantumCode inputWord runBlock blockWord)
open FairTapeMachine (Code)
open CircuitInverter (Sized sized_iff fits_computed)
open StackProgramCompose (Outputs)
open WordAlgorithmCalc (Fits Computes identity)
open WordAlgorithmJoin (digits plus)
open WordAlgorithmGrowth (Poly self)
open WordAlgorithmPair (pair pack)
open WordAlgorithmRelease (literal)
open WordAlgorithmFlush (fits_of_computes)
open VerifierInputBlock (Fields)
open GateStream (Block encode decode)
open GateArithmeticPacket (cat)
open GateArithmeticTable (room)
open WordAlgorithmPredicate (iteWord)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2600

variable {d : ℕ → ℕ} (B : Family d)

abbrev Data (d : ℕ → ℕ) := Σ n, Bits (d n)

def bytes (x : Data d) := pack x.1 (List.ofFn x.2)

def block (x : Data d) : Block :=
  ⟨B.wires x.1,prepare (B.data x.1) (B.ancilla x.1) (B.initial x.1 x.2) ++ B.word x.1,[],[]⟩

def packet (x : Data d) : Message :=
  if B.readout.Fits x.1 (B.data x.1) then encode (B.block x) else []

include B in
theorem fit : Fits (fun x : Data d => x.1) bytes := by
  have H := B.fields.1.poly.add ((self id).add (WordAlgorithmGrowth.const id 1))
  apply (H.restrict (fun x : Data d => x.1)).mono
  intro x
  simp only [bytes,WordAlgorithmPair.pack_len,List.length_ofFn,id_eq]
  omega

theorem packets : Computes (fun x : Data d => x.1) bytes B.packet := by
  let n := fun x : Data d => x.1
  have F := B.fit
  have N := WordAlgorithmPair.head (a := n) (v := fun x : Data d => List.ofFn x.2) F
  obtain ⟨D,C,Q,S,W⟩ := B.fields
  have c := C.invoke F N
  have q := Q.invoke F N
  have a := S.invoke F N
  have i := (ports_sized D C).invoke F N
  have z := WordAlgorithmTable.bits F c
    (g := fun x => fun _ => false) (literal (room F c) [false])
  have initial : Computes n bytes (fun x => List.ofFn (B.initial x.1 x.2)) := by
    apply (cat F (identity n bytes) z).output
    intro x
    rw [Family.initial,payload_list]
    simp [pack,bytes,n]
  have init := prepare_uniform (fun x : Data d => B.initial x.1 x.2) F q i a initial
  have list := WordAlgorithmList.concatenate F init (N.seq (W.restrict n))
  have empty := literal F [false]
  have fields : Fields n bytes B.block := by
    refine ⟨plus F q (plus F i a),?_,empty,empty⟩
    simp only [block,Block.raw,List.map_append]
    exact list
  exact iteWord F (fits_computed B.readout F N q) (fields.bytes F) (literal F [])

theorem writer_exists :
    ∃ M : Machine, ∀ n (y : Bits (d n)), Outputs M n (inputWord n y) (B.packet ⟨n,y⟩) := by
  obtain ⟨M,h⟩ := WordAlgorithmRelease.machine B.packets (fits_of_computes B.packets B.fit)
  refine ⟨M,fun n y => ?_⟩
  rw [show inputWord n y = bytes (d := d) ⟨n,y⟩ from by
    simp [bytes,pack,inputWord,GateStream.unary,StackProgramUnary.ones]]
  exact h ⟨n,y⟩

theorem to_quantum : ∃ Q : QuantumCode d, Q.execute = B.run := by
  obtain ⟨M,ok⟩ := B.writer_exists
  let Q : QuantumCode d := ⟨M,B.readout,.chronological,B.fields.1.poly⟩
  refine ⟨Q,?_⟩
  funext n y
  obtain ⟨v,ran,out⟩ := ok n y
  by_cases h : B.readout.Fits n (B.data n)
  · rw [packet,ite_eq_left h] at out
    have parsed := Q.parsed_of_output n y ran (by rw [out,GateStream.decode_encode])
    have full : B.readout.Fits n (B.data n + (ports d B.reserve n + B.ancilla n)) :=
      ⟨h.1.trans_le (Nat.le_add_right _ _),h.2.1.trans (Nat.le_add_right _ _),h.2.2⟩
    rw [Q.execute_valid n y parsed full]
    simp only [Q,block,blockWord,List.append_nil,wires]
    rw [prepared,read_front _ _ _ _ _ h,Family.run,PMF.map_comp]
  · rw [packet,ite_eq_right h] at out
    have fail : Q.parsed n y = none := by
      change (M.run n (inputWord n y)).bind _ = none
      rw [ran,Option.bind_some,out,GateStream.decodeMetered_fst]
      rfl
    exact (Q.execute_invalid n y fail).trans (B.invalid n y h).symm

/--
A single clocked inverter implements the circuit family on every image,
preserving its full output distribution.
-/
theorem to_code : ∃ C : Code backend d, C.run = B.run := by
  obtain ⟨Q,e⟩ := B.to_quantum
  exact ⟨.call Q,e⟩

end
end OwfCommit.CircuitBasis.Family
