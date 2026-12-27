import OwfCommit.Circuits.Participants.SelectorPacket
import OwfCommit.Circuits.Uniform.ClockEval
import OwfCommit.Circuits.Simulation.SimulatorDriver

/-!
# Total uniform computation of the switch settings

All fields and all rejection tests are computed from the input ports.
This includes the sizes of all three decoded gate lists, since a general
NAND clock can return an over-budget packet. Only the forward list drives
the quantum array. No assumption is made on the raw machine output.
-/

namespace OwfCommit.CircuitSelector

open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits size plus number)
open WordAlgorithmRelease (literal)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmSequence (serial count)
open WordAlgorithmPair (pack pair)
open WordAlgorithmSlice (joinWords)
open WordAlgorithmPredicate (Checks transfer natLt iteWord)
open VerifierInputBlock (fields)
open VerifierInputList (Commands)
open GateStream (Block rawStep encodeStep)
open GateArithmeticPacket (cat)
open HonestImplementationBits (len)
open CircuitBoolean (Clock)
open CircuitModel (Network Controller)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2200

variable {X : Type} {r n : X → ℕ} {u w : X → Message} {J : X → Job}

/-- The initial record still contains arbitrary unvalidated bytes. -/
structure Fields (r : X → ℕ) (u : X → Message) (J : X → Job) : Prop where
  limit : Computes r u (digits fun x => (J x).limit)
  received : Computes r u (fun x => [(J x).received])
  valid : Computes r u (fun x => [(J x).valid])
  memory : Computes r u (digits fun x => (J x).memory)
  bytes : Computes r u (fun x => (J x).bytes)

namespace Fields

variable (input : Fits r u) (F : Fields r u J)

include input F

theorem block_size : Computes r u (digits fun x => (J x).block.size) := by
  have B := fields input F.bytes
  have k := plus input (plus input (plus input B.qubits
    (count input B.forward)) (count input B.matchPhase)) (count input B.zeroPhase)
  exact k.output (fun x => by simp only [digits,Block.raw,List.length_map,Job.block,Block.size])

theorem good : Checks r u (fun x => (J x).Good) := by
  have got : Checks r u (fun x => (J x).received = true) := by
    simpa only [Checks,Bool.decide_eq_true] using F.received
  have ready : Checks r u (fun x => (J x).valid = true) := by
    simpa only [Checks,Bool.decide_eq_true] using F.valid
  have ok : Checks r u (fun x => (GateStream.decode (J x).bytes).isSome = true) := by
    simpa only [Checks,Bool.decide_eq_true] using VerifierInputBlock.valid input F.bytes
  have fit := WordAlgorithmPredicate.not input
    (natLt input (fields input F.bytes).qubits F.memory)
  have room := WordAlgorithmPredicate.not input (natLt input F.limit (F.block_size input))
  apply transfer (WordAlgorithmPredicate.and input got
    (WordAlgorithmPredicate.and input ready (WordAlgorithmPredicate.and input ok
      (WordAlgorithmPredicate.and input fit room))))
  intro x
  simp only [Job.Good,Job.block,not_lt]

theorem header : Computes r u (fun x => (J x).header) := by
  have ok := F.good input
  have width := (fields input F.bytes).qubits
  have mem := iteWord input ok F.memory (number input 0)
  have suffix := iteWord input ok (WordAlgorithmSub.minus input width F.memory) (number input 0)
  have a : Computes r u (digits fun x => (J x).bits) :=
    mem.output fun x => by simp only [digits,Job.bits]; split <;> rfl
  have b : Computes r u (digits fun x => (J x).env) :=
    suffix.output fun x => by simp only [digits,Job.env,Job.block]; split <;> rfl
  exact cat input F.received (cat input ok (WordAlgorithmPair.mk input a b))

theorem commands : Commands r u (fun x => (J x).steps.map rawStep) := by
  have B := fields input F.bytes
  have silent := literal input (serial encodeStep [])
  apply (iteWord input (F.good input) B.forward silent).output
  intro x
  change _ = serial encodeStep ((J x).steps.map rawStep)
  by_cases h : (J x).Good
  · rw [ite_eq_left h,Job.steps,dite_eq_left h,CircuitBorn.widen_raw]
    rfl
  · rw [ite_eq_right h,Job.steps,dite_eq_right h,List.map_nil]

end Fields

/-- The bounded generator exposes a clock and an optional packet. -/
structure Source where
  limit : ℕ → ℕ
  packet : ℕ → Message → Option Message

namespace Source

def network (B : Network) : Source := ⟨B.gates.limit,B.output⟩
def controller (A : Controller) : Source := ⟨A.choose.fuel,A.choose.run⟩

variable (S : Source)

structure Uniform : Prop where
  bounded : Poly id S.limit
  take_eq : ∀ n (w : Message), S.packet n (w.take (S.limit n)) = S.packet n w
  compute : ∀ {Y : Type} {s k : Y → ℕ} {v z : Y → Message},
    Fits s v → Computes s v (digits k) → Computes s v z →
    Computes s v (digits fun y => S.limit (k y)) ∧
    Computes s v (fun y => [(S.packet (k y) (z y)).isSome]) ∧
    Computes s v (fun y => (S.packet (k y) (z y)).getD [])

theorem network_uniform (B : Network) : (network B).Uniform := by
  refine ⟨B.gates.limit_poly,?_,?_⟩
  · intro n w
    have same := B.gates.run_agree n (w := w.take (B.gates.limit n)) (v := w)
      (by simp)
    simp only [network,Network.output,same]
  · intro Y s k v z input K Z
    refine ⟨B.gates.limit_computes input K,?_,B.gates.value_computes input K Z⟩
    exact (B.gates.success_computes input K Z).output (fun y => by
      simp only [network,Network.output,Option.isSome_map])

theorem controller_uniform (A : Controller) : (controller A).Uniform := by
  refine ⟨⟨A.choose.coefficient,A.choose.degree,fun _ => le_rfl⟩,A.choose.run_take,?_⟩
  intro Y s k v z input K Z
  obtain ⟨_,word,ok⟩ := WordAlgorithmTotal.machine input A.choose.compile Z K
  refine ⟨WordAlgorithmMul.fuel input K A.choose.coefficient A.choose.degree,?_,?_⟩
  · exact ok.output (fun y => by simp only [controller,← A.choose.correct,Option.isSome_map])
  · exact word.output (fun y => by simp only [controller,← A.choose.correct,WordAlgorithmTotal.output])

structure Query where
  clock : ℕ
  dim : ℕ
  message : Message

def start (n : ℕ) := initial (S.limit n)
  (S.packet n (SharedOpeningProgram.Query.source n).encode)

def load (x : Query) := invoke (S.limit x.clock) x.dim (S.packet x.clock x.message)

def key (x : Query) :=
  pack x.clock (joinWords (Clock.pad (S.limit x.clock+2) (binary x.dim))
    (Clock.pad (S.limit x.clock) x.message))

def length (n : ℕ) := n + 3*S.limit n + 9

@[simp] theorem key_length (x : Query) : (S.key x).length = S.length x.clock := by
  simp only [key,WordAlgorithmPair.pack_len,WordAlgorithmSlice.joinedLen,
    Clock.pad_length,length]
  omega

variable {S}

theorem Uniform.key_bound (a : S.Uniform) : Poly id S.length :=
  ((self id).add ((const id 3).mul a.bounded)).add (const id 9)

theorem Uniform.start (a : S.Uniform) : Fields id (digits id) S.start := by
  have F : Fits (id : ℕ → ℕ) (digits id) := WordAlgorithmJoin.fit.mpr (self _)
  have N := identity id (digits id)
  have qry : Computes id (digits id) (fun n => (SharedOpeningProgram.Query.source n).encode) :=
    cat F (literal F [false,false]) (VerifierInputField.unary F N)
  obtain ⟨L,got,V⟩ := a.compute F N qry
  have p := WordAlgorithmScan.prefixLen F V
  exact ⟨L,got,natLt F p (len F V),p,VerifierInputField.suffix F V⟩

theorem Uniform.load (a : S.Uniform) : Fields (fun x => (S.key x).length) S.key S.load := by
  let r := fun x => (S.key x).length
  let left := fun x : Query => Clock.pad (S.limit x.clock+2) (binary x.dim)
  let right := fun x : Query => Clock.pad (S.limit x.clock) x.message
  have input : Fits r S.key := self r
  have F : Fits r (pair Query.clock (fun x => joinWords (left x) (right x))) := input
  have N := WordAlgorithmPair.head F
  have body := WordAlgorithmPair.tail F
  obtain ⟨D,W⟩ := WordAlgorithmSlice.split (u := left) (v := right)
    (fits_of_computes body F)
  have dimension : Computes r S.key (fun x => low (S.limit x.clock) x.dim) :=
    (MachineNP.Prepare.decode F (body.seq D)).output (fun x => Clock.decode_pad _ _)
  have query : Computes r S.key (fun x => x.message.take (S.limit x.clock)) :=
    (MachineNP.Prepare.decode F (body.seq W)).output (fun x => Clock.decode_pad _ _)
  have p := WordAlgorithmSub.minus input (len input dimension) (number input 1)
  have bits := cat input (WordAlgorithmBit.uniformBits input p false) (literal input [true])
  obtain ⟨L,got,V⟩ := a.compute input N query
  refine ⟨L,?_,?_,p,?_⟩
  · exact got.output (fun x => by simp only [Source.load,invoke,a.take_eq])
  · exact (WordAlgorithmEqual.words input dimension bits).output
      (fun x => by simp [Source.load,invoke,power,code,exponent])
  · exact V.output (fun x => by simp only [Source.load,invoke,a.take_eq])

end Source

end
end OwfCommit.CircuitSelector
