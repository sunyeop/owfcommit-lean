import OwfCommit.Simulation.Randomness.InitCommands
import OwfCommit.Simulation.Coherent.Shape
import OwfCommit.Simulation.BranchWeights.Spec

/-! Prepare the coherent controller's initial trace. The output flag,
unary clock, empty measurement slots, and all work bits start at zero.
Only the public header and the uniform draw register receive gates. -/
namespace OwfCommit.SimulatorCoinsInitShape

open Matrix SimulatorCost FiniteGateSet
open VerifierInputWalk (Steps)
open PhysicalGateSupport (stepBlockCheck)
open UniformWordMachine (Machine)
open StackProgramCode (Word)
open CoherentSimulationPad (zeros)
open CoherentSimulationShape
open CoherentSimulationScatter (desc)
open RoundSchedulePlan (bytes)
open ProverResponseLaw (insert)
open GateStream (rawStep)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmMul WordAlgorithmBit
open VerifierInputList (Commands)

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {d : ℕ} (B : Setup) (M : Machine)

def prepare : Steps (physical B M) :=
  SimulatorCoinsInit.init (physical B M) (3+B.p) (B.header ++ zeroes (B.t+1)) B.c

private def suffix :=
  zeroes (B.t*B.k) ++ zeroes (work B M) ++ zeroes (outputs B) ++ [false,false]

private theorem blanks :
    zeroes (workspace B M) = [false] ++
      List.replicate ((B.header ++ zeroes (B.t+1)).length + B.c) false ++ suffix B M := by
  have len : workspace B M = 1 + ((B.header ++ zeroes (B.t+1)).length+B.c) +
      (B.t*B.k + work B M + outputs B + 2) := by
    rw [work_eq,reads,List.length_append,zeroes_len]
    omega
  have endEq : zeroes (B.t*B.k + work B M + outputs B + 2) = suffix B M := by
    rw [zeroes_add,zeroes_add,zeroes_add,suffix]
    rfl
  rw [len,zeroes_add,endEq,zeroes_add]
  rfl

/-- The undisturbed input columns have the canonical zero workspace label. -/
theorem blank_at (dim : 2^B.p = d) (j : Fin d) :
    place B M dim (zeroes (workspace B M)) j =
      CanonicalFlagCoordinates.address dim.ge (finProdFinEquiv (j,(0 : Fin (2^workspace B M)))) := by
  have zero : bits (workspace B M) (zeroes (workspace B M)) = zeros (workspace B M) := by
    apply List.ofFn_injective
    rw [of_bits (zeroes_len _),of_zero]
  simp only [place,zero,CoherentSimulationPad.zero,Function.Embedding.coeFn_mk]

theorem start_eq (dim : 2^B.p = d) :
    run (prepare B M) * insert (place B M dim (zeroes (workspace B M))) =
      ∑ x : Bits B.c, (invSqrtTwo^B.c : ℂ) •
        insert (atState B M dim false x 0 [] (zeros (outputs B))) := by
  apply SimulatorCoinsInit.start_eq _ _ (fun i => lead B dim i ++ [false]) (suffix B M)
  · intro i
    rw [List.length_append,lead_length,List.length_singleton]
    omega
  · intro i
    change desc (place B M dim (zeroes (workspace B M)) i) = _
    rw [desc_place B M dim _ (zeroes_len _),blanks]
    simp only [List.append_assoc]
  · intro x i
    change desc (atState B M dim false x 0 [] (zeros (outputs B)) i) = _
    rw [desc_state B M dim false x (Nat.zero_le _) (Nat.zero_le _)]
    simp only [traceWord,input,clock,bytes,suffix,of_zero,List.replicate_zero,Nat.sub_zero,
      List.length_nil,List.flatMap_nil,List.append_nil,List.append_assoc,List.cons_append,
      List.nil_append]

/-- Every initialization gate respects the physical register size. -/
theorem blockCheck (dim : 2^B.p = d) :
    (prepare B M).all (stepBlockCheck (d * 2^workspace B M)) = true := by
  have eq : d * 2^workspace B M = 1 * 2^(physical B M - 2) := by
    rw [physical,Nat.add_sub_cancel,pow_add (2 : ℕ) B.p (workspace B M),dim,one_mul]
  rw [eq]
  exact SimulatorCoinsInit.blockCheck 1 (by omega)

theorem length_le :
    (prepare B M).length ≤ B.header.length + (B.t+1) + B.c := by
  simpa only [prepare,List.length_append,zeroes_len] using
    (SimulatorCoinsInit.length_le (q := physical B M) (b := 3+B.p)
      (header := B.header ++ zeroes (B.t+1)) (c := B.c))

/-- Identify the initialized column for every physical program with this preparation,
independently of the operations that follow. -/
theorem canonical (dim : 2^Nat.clog 2 d = d)
    (k t c : ℕ) (header : Word)
    (forward : Steps (physical ⟨Nat.clog 2 d,k,t,c,header⟩ M)) :
    let B : Setup := ⟨Nat.clog 2 d,k,t,c,header⟩
    let W : PhysicalWorkspace.Program d := ⟨workspace B M,Nat.succ_pos _,forward⟩
    run (prepare B M) * insert (SimulationBranchSpec.start W) =
      ∑ x : Bits c, (invSqrtTwo^c : ℂ) •
        insert (atState B M dim false x 0 [] (zeros (outputs B))) := by
  intro B W
  have start : SimulationBranchSpec.start W = place B M dim (zeroes (workspace B M)) := by
    ext i : 1
    exact (blank_at B M dim i).symm
  rw [start]
  exact start_eq B M dim

section Uniform

variable {X : Type} {r : X → ℕ} {u : X → Word} {S : X → Setup}

/-- The physical width can be supplied by the common layout arithmetic. -/
theorem commands (h : Fits r u)
    (Q : Computes r u (digits fun x => physical (S x) M))
    (P : Computes r u (digits fun x => (S x).p))
    (T : Computes r u (digits fun x => (S x).t))
    (H : Computes r u (fun x => (S x).header))
    (C : Computes r u (digits fun x => (S x).c)) :
    Commands r u (fun x => (prepare (S x) M).map rawStep) :=
  SimulatorCoinsInitCommands.commands h Q (plus h (number h 3) P)
    (GateArithmeticPacket.cat h H (uniformBits h (plus h T (number h 1)) false)) C

/-- Compute the workspace width directly from the five public setup fields. -/
theorem width (h : Fits r u)
    (P : Computes r u (digits fun x => (S x).p))
    (K : Computes r u (digits fun x => (S x).k))
    (T : Computes r u (digits fun x => (S x).t))
    (H : Computes r u (fun x => (S x).header))
    (C : Computes r u (digits fun x => (S x).c)) :
    Computes r u (digits fun x => workspace (S x) M) := by
  have one := number h 1
  have R := plus h (plus h (plus h (HonestImplementationBits.len h H) (plus h T one)) C) (times h T K)
  have O := plus h one (GateStreamCodeLayer.extent h (plus h P K) K)
  have time := GateArithmeticEmit.clock h R M
  have cap := plus h (plus h (times h (number h 2) R) one) time
  have workBits := times h (plus h time one) (GateArithmeticCoord.wires h cap M.program)
  exact plus h (plus h one (plus h (plus h (plus h R workBits) O) one)) one

/-- An unconditional uniform emitter given just the public setup fields. -/
theorem emit (h : Fits r u)
    (P : Computes r u (digits fun x => (S x).p))
    (K : Computes r u (digits fun x => (S x).k))
    (T : Computes r u (digits fun x => (S x).t))
    (H : Computes r u (fun x => (S x).header))
    (C : Computes r u (digits fun x => (S x).c)) :
    Commands r u (fun x => (prepare (S x) M).map rawStep) :=
  commands M (S := S) h (plus h (plus h P (width M (S := S) h P K T H C)) (number h 2)) P T H C

end Uniform
end
end OwfCommit.SimulatorCoinsInitShape
