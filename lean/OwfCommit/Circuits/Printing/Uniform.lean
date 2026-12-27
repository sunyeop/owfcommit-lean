import OwfCommit.Circuits.Printing.Source
import OwfCommit.Circuits.PrivateRegisters.Plan

/-!
# Generating all gates from the original statement

The uniform directed compiler is used to compute the graph internally.
The private dimension is a binary field, including on the silent branch.
The classical input does not include the witness, the reference size,
a bank size, an adjacency matrix or an already generated simulator query.
-/
namespace OwfCommit.PrintedCircuit

open ArgumentReduction
open UniformDirectedCompiler (Compiler)
open WordAlgorithmCalc (Computes Fits)
open WordAlgorithmJoin (digits plus number)
open WordAlgorithmMul (times)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmPredicate (iteWord)
open TranscriptCircuit (Simulator Subject extent allocationSize allocationBank_eq
  bankWidth_computes)
open TranscriptBuffer (Processor)
open CircuitSimulatorTrace (wires)
open VerifierInputList (Commands)
open GateStream (rawStep encodeStep)
open WordAlgorithmSequence (serial)
open UniformTuringMachine (computes_iff)
open PrivateDimension (inactiveVerifier one)
open WordAlgorithmGrowth (Poly)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 270000
set_option maxRecDepth 3100

theorem power_fit (p : ℕ) : 2^wires (2^p) = 2^p := by
  rw [wires,Nat.clog_pow _ _ Nat.one_lt_two]

variable {X : Type} {r n p a : X → ℕ} {u v : X → Message}

theorem header_code (F : Fits r u) (P : Computes r u (digits p)) (V : Computes r u v)
    (A : Computes r u (digits a)) :
    Commands r u (fun x => (header (v x) (a x) (power_fit (p x))).map rawStep) := by
  have W : Computes r u (digits fun x => wires (2^p x)) :=
    P.output fun x => by simp only [digits,wires,Nat.clog_pow _ _ Nat.one_lt_two]
  have L := plus F (times F (number F 2) (HonestImplementationBits.len F V)) (number F 1)
  have T := CircuitBasis.prepare_uniform (fun i => tag (v i)) F W L A (tag_code F V)
  exact T.output fun i => congrArg (serial encodeStep) (move_raw _ _).symm

variable {R : Relation} (D : Compiler R) {H : Processor} (S : Simulator H) (A : Subject)

local notation "D₀" => D.toBinary.toReduction

theorem bank_code (F : Fits r u) (N : Computes r u (digits n)) (V : Computes r u v)
    (P : Computes r u (digits p)) :
    Computes r u (digits fun i => bankWidth D₀ S A (n i) (v i) (2^p i)) := by
  have G := (graphTable D F N V).1
  have L := HonestImplementationBits.len F V
  have space := plus F P (plus F (times F (number F 2) L) (number F 1))
  have size := plus F (plus F (plus F N G) space) (number F 1)
  apply (bankWidth_computes (S.record A).coefficient (S.record A).degree F N size).output
  intro i
  exact congrArg StackProgramUnary.ones (allocationBank_eq D₀ _ _ _ _ _)

def compiled (n : ℕ) (x : Message) (p : ℕ) : Message :=
  (program D₀ S A n x (2^p) (power_fit p)).packet.code

theorem compile (F : Fits r u) (N : Computes r u (digits n)) (V : Computes r u v)
    (P : Computes r u (digits p)) :
    Computes r u (fun i => compiled D S A (n i) (v i) (p i)) := by
  let f := fun i => enlarged D (S.record A).coefficient (S.record A).degree (n i) (v i) (p i)
  have q : Computes r u (fun i => (f i).input) := graph_input D _ _ F N V P
  have c : Computes r u (fun i => single (S.algorithm A) (f i)) :=
    q.seq (((single_code (S.algorithm A)).restrict f).raise (fits_of_computes q F))
  have B := bank_code D S A F N V P
  have G := header_code F P V B
  exact Flat.preface_code (U := fun i => flat (S.algorithm A) (f i))
    (g := fun i => header (v i) (bankWidth D₀ S A (n i) (v i) (2^p i)) (power_fit (p i)))
    F G c

def output (b : Request) : Message :=
  if hd : 2^wires b.d = b.d then (program D₀ S A b.n b.x b.d hd).packet.code
  else (program D₀ S inactiveVerifier b.n b.x 1 one).packet.code

theorem pick {Y : Type} (g : ∀ d : ℕ, 2^wires d = d → Y) (v : Y) (d : ℕ) :
    (if 2^Nat.clog 2 d = d then g (2^Nat.clog 2 d) (power_fit (Nat.clog 2 d)) else v) =
    if h : 2^wires d = d then g d h else v := by
  by_cases h : 2^Nat.clog 2 d = d
  · rw [ite_eq_left h,dite_eq_left h]
    have t : (⟨_,power_fit (Nat.clog 2 d)⟩ : {k : ℕ // 2^wires k = k}) = ⟨_,h⟩ :=
      Subtype.ext h
    exact congrArg (fun z : {k : ℕ // 2^wires k = k} => g z.val z.property) t
  · rw [ite_eq_right h,dite_eq_right h]

theorem generated : Request.Generates (output D S A) := by
  obtain ⟨V,P,C⟩ := Request.decoded
  have active := compile D S A Request.room Request.parameter V P
  have idle := compile D S inactiveVerifier Request.room Request.parameter V (number Request.room 0)
  apply (iteWord Request.room C active idle).output
  intro b
  exact pick (fun d h => (program D₀ S A b.n b.x d h).packet.code)
    (compiled D S inactiveVerifier b.n b.x 0) b.d

theorem source_writer : ∃ W : Writer, ∀ b : Request, W.output b.input = output D S A b := by
  obtain ⟨w,h,e⟩ := CircuitSimulatorMask.total (generated D S A)
  exact ⟨⟨w,(computes_iff w).mpr h⟩,e⟩

theorem Writer.source_size (W : Writer) :
    Poly Request.size (fun i => (W.output i.input).length) :=
  W.bound.compose (a := Request.input) Request.budget

end
end OwfCommit.PrintedCircuit
