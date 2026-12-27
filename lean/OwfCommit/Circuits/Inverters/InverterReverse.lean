import OwfCommit.Circuits.Inverters.Inverter
import OwfCommit.Circuits.GateLists.GatesUniform
import OwfCommit.Hashing.TargetReduction.Arithmetic
import OwfCommit.Binding.PaddedFairTape

/-!
# From fixed-wiring inverters to the finite-program model

The transducer traverses the fixed locations and emits only enabled
instructions, in their original order. The fair-tape instruction can
sample a polynomial majorant of the required number of coins. The
transducer computes the used prefix length from the payload length and
the two coin counts. No machine for the image length is required.
-/
namespace OwfCommit.CircuitInverter

open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits plus)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmPair (pack pair)
open UniformWordMachine (Machine)
open StackProgramCompose (Outputs)
open GateStream (Block encode decode_encode)
open FairTapeMachine (Code WidthCode append append_cells)
open PaddedFairTape (cap cap_poly split bind_split)
open UniformInverter (backend inputWord QuantumCode runBlock blockWord Readout)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

namespace Reverse

variable (A : Inverter)

/-- One chronological block, with no phase or rewind instructions. -/
def block (x : Input) : Block := ⟨A.qubits x.1,(A.circuit x).word,[],[]⟩

theorem block_uniform :
    Computes (fun x => (query x).length) query (fun x => encode (block A x)) := by
  have F : Fits (fun x => (query x).length) query := self _
  have N := WordAlgorithmPair.head (a := Prod.fst) (v := Prod.snd) F
  have Q := A.qubits_uniform.invoke F N
  have D : Computes (fun x => (query x).length) query (digits fun x => (A.circuit x).depth) :=
    (A.sweeps_uniform.invoke F N).output fun x => congrArg StackProgramUnary.ones (A.fixed x).symm
  have gates := CircuitGates.commands_of_access (C := A.circuit) F Q D A.access.access
  have empty := WordAlgorithmRelease.literal F [false]
  have fields : VerifierInputBlock.Fields (fun x => (query x).length) query (block A) :=
    ⟨Q,gates,empty,empty⟩
  exact fields.bytes F

/-- Even if the requested flag or candidate field does not fit, both
models assign unit probability to failure. -/
theorem block_exact (x : Input) :
    runBlock .chronological A.layout x.1 (block A x) = A.execute x := by
  rw [Inverter.execute,CircuitBorn.born_word]
  by_cases h : A.layout.Fits x.1 (A.qubits x.1)
  · simp only [runBlock,block,h,ite_true,blockWord,List.append_nil]
  · have bad : A.layout.read x.1 (A.qubits x.1) = fun _ => none := by
      funext j
      simp only [Readout.read,dite_eq_right h]
    rw [bad]
    simp only [runBlock,block,h,ite_false]
    exact (PMF.map_const _ _).symm

/-- The total payload contains an image and a full padded tape. This
operation does not take an image width as input. -/
def shorten (c k n : ℕ) (v : Message) : Message :=
  v.take (v.length - cap c k n + A.coins n)

def trim (c k : ℕ) (x : Input) : Input := (x.1,shorten A c k x.1 x.2)

theorem emit (c k : ℕ) :
    Computes (fun x => (query x).length) query
      (fun x => encode (block A (trim A c k x))) := by
  have F : Fits (fun x => (query x).length) query := self _
  have N := WordAlgorithmPair.head (a := Prod.fst) (v := Prod.snd) F
  have V := WordAlgorithmPair.tail (a := Prod.fst) (v := Prod.snd) F
  have tape := WordAlgorithmMul.fuel F N c k
  have image := WordAlgorithmSub.minus F (HonestImplementationBits.len F V) tape
  have cut := WordAlgorithmSlice.take F V (plus F image (A.coins_uniform.invoke F N))
  have request : Computes (fun x => (query x).length) query
      (fun x => query (trim A c k x)) := WordAlgorithmPair.mk F N cut
  exact request.seq (((block_uniform A).restrict (trim A c k)).raise
    (fits_of_computes request F))

private theorem input_eq {m : ℕ} (n : ℕ) (w : Bits m) :
    inputWord n w = query (n,List.ofFn w) := by
  simp [inputWord,GateStream.unary,query,pack,StackProgramUnary.ones]

/-- The width bound is used solely to choose a clock. The finite
program itself parses the unary parameter from the actual input. -/
theorem generator (d : ℕ → ℕ) (hd : Poly id d) (c k : ℕ) :
    ∃ M : Machine, ∀ n (w : Bits (d n + cap c k n)),
      Outputs M n (inputWord n w)
        (encode (block A (n,shorten A c k n (List.ofFn w)))) := by
  let X := (n : ℕ) × Bits (d n + cap c k n)
  let p := fun z : X => z.1
  let i := fun z : X => (z.1,List.ofFn z.2)
  have tape : Poly id (cap c k) := cap_poly c k
  have fits : Fits p (fun z => query (i z)) := by
    have bound := ((self id).add ((hd.add tape).add (const id 1))).restrict p
    apply bound.mono
    intro z
    simp only [query,i,WordAlgorithmPair.pack_len,List.length_ofFn,p,id_eq,le_refl]
  have run := ((emit A c k).restrict i).raise fits
  obtain ⟨M,ok⟩ := WordAlgorithmRelease.machine run (fits_of_computes run fits)
  refine ⟨M,fun n w => ?_⟩
  rw [input_eq]
  exact ok ⟨n,w⟩

theorem taped (d : ℕ → ℕ) (hd : Poly id d) (c k : ℕ) :
    ∃ Q : QuantumCode (fun n => d n + cap c k n), ∀ n w,
      Q.execute n w = A.execute (n,shorten A c k n (List.ofFn w)) := by
  obtain ⟨M,ok⟩ := generator A d hd c k
  have tape : Poly id (cap c k) := cap_poly c k
  let Q : QuantumCode (fun n => d n + cap c k n) := ⟨M,A.layout,.chronological,hd.add tape⟩
  refine ⟨Q,fun n w => ?_⟩
  obtain ⟨r,done,out⟩ := ok n w
  have parsed := Q.parsed_of_output n w done (by rw [out,decode_encode])
  rw [QuantumCode.execute,parsed]
  exact block_exact A _

private theorem split_cells {a b : ℕ} (h : a ≤ b) (used : Bits a) (spare : Bits (b-a)) :
    List.ofFn ((split h).symm (used,spare)) = List.ofFn used ++ List.ofFn spare := by
  have copy {p q : ℕ} (e : p = q) (w : Bits q) :
      List.ofFn ((Equiv.cast (congrArg Bits e)).symm w) = List.ofFn w := by
    subst q
    rfl
  change List.ofFn ((Equiv.cast (congrArg Bits (Nat.add_sub_of_le h).symm)).symm
    ((TwoPhaseCommitment.splitTape a (b-a)).symm (used,spare))) = _
  rw [copy (Nat.add_sub_of_le h).symm,← FairTapeMachine.append_eq,append_cells]

/-- All sampled suffixes agree on the logical query. In particular
there is no conditioning on a rare event or rejection sampling. -/
theorem shorten_tape (c k n : ℕ) (h : A.coins n ≤ cap c k n)
    {m : ℕ} (y : Bits m) (used : Bits (A.coins n)) (spare : Bits (cap c k n - A.coins n)) :
    shorten A c k n (List.ofFn (append y ((split h).symm (used,spare)))) =
      List.ofFn y ++ List.ofFn used := by
  rw [shorten,append_cells,split_cells,← List.append_assoc]
  have len : (List.ofFn y ++ List.ofFn used ++ List.ofFn spare).length - cap c k n +
      A.coins n = (List.ofFn y ++ List.ofFn used).length := by
    simp only [List.length_append,List.length_ofFn]
    omega
  rw [len,List.take_left]

open TargetReductionArithmetic (constCode mul power add unary) in
def width (c k : ℕ) : WidthCode (cap c k) :=
  mul (constCode c) (power (add unary (constCode 1)) k)

end Reverse

/-- One finite code for all security parameters and all images.
The equality is of the entire output law before any success test. -/
theorem to_code (A : Inverter) (d : ℕ → ℕ) (hd : Poly id d) :
    ∃ B : Code backend d, B.run = A.run d := by
  obtain ⟨c,k,bound⟩ := A.coins_uniform.poly
  have fits (n : ℕ) : A.coins n ≤ cap c k n := bound n
  obtain ⟨Q,exactQ⟩ := Reverse.taped A d hd c k
  let next : Code backend (fun n => d n + cap c k n) := .call Q
  refine ⟨.fair hd (cap_poly c k) (Reverse.width c k) next,?_⟩
  funext n y
  rw [Code.run_fair,bind_split (fits n),Inverter.run]
  apply congrArg (PMF.bind _)
  funext used
  have same (spare : Bits (cap c k n - A.coins n)) :
      next.run n (append y ((split (fits n)).symm (used,spare))) =
        A.execute (n,List.ofFn y ++ List.ofFn used) := by
    change Q.execute n (append y ((split (fits n)).symm (used,spare))) = _
    rw [exactQ,Reverse.shorten_tape]
  simp only [same,PMF.bind_const]

end
end OwfCommit.CircuitInverter
