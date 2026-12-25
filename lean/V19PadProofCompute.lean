import V19PadProofFrame

/-! Compute the normalized family on all inputs. The new transducer always halts at the declared output length, including on a timeout of the original evaluator. -/
namespace OwfCommit.V19PadProofCompute

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FairTapeMachine (WidthCode WidthProgram Code original append_cells)
open V19CircuitProofTable (room lift source extended)
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine Result)
open V19HonestProofBits (len width)
open V19UniformInverter (backend inputWord QuantumCode ClassicalCode)
open V19PooledInverterSynthesis (Polynomial)
open V19PadProofInput
open V19PadProofFrame
open V19HashProofValid (of_sized)
open V19HonestProofClassical (returned)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {X : Type} {r n : X → ℕ} {u z : X → Word}

theorem encode (M : Machine) (input : Fits r u) (N : Computes r u (digits n))
    (Z : Computes r u z) : Computes r u (fun x => List.ofFn (storeWord (extent M (n x)) (z x))) := by
  have E := V19RoutineProofWidth.invoke (control M) input N
  have B := take input (V19RoutineProofScan.wrap input Z) E
  have out := cat input B (uniformBits input (minus input E (len input B)) false)
  exact out.output (fun _ => (of_sized _ _).symm)

variable (C : ClassicalCode d)

theorem uniform : Uniform (translate C) := by
  intro X r n u y input N Y
  exact encode _ input N Y

theorem total :
    ∃ M : Machine, ∀ n x, Outputs M n (inputWord n x) (List.ofFn (family C n x)) := by
  obtain ⟨input,N,V⟩ := inputs (show Polynomial id from self id)
  have O := (V19RoutineProofTotal.machine input C.machine (identity _ _) N).2.1
  have E := encode C.machine input N O
  obtain ⟨M,run⟩ := machine E (fits_of_computes E input)
  exact ⟨M,fun n x => run ⟨n,x⟩⟩

theorem computable :
    ∃ D : ClassicalCode (extent C.machine), D.eval = family C ∧
      ∀ n x, Outputs D.machine n (inputWord n x) (List.ofFn (family C n x)) := by
  obtain ⟨M,ok⟩ := total C
  let D : ClassicalCode (extent C.machine) := ⟨M,polynomial C.machine⟩
  refine ⟨D,?_,ok⟩
  funext n x
  obtain ⟨a,run,out⟩ := ok n x
  have len : a.output.length = extent C.machine n := by rw [out,List.length_ofFn]
  exact List.ofFn_injective ((D.eval_valid n x run len).trans out)

end OwfCommit.V19PadProofCompute
