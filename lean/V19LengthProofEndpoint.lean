import V19LengthProofSize
import V19LengthProofGame

/-! A length-preserving family for the base hash reduction. Its public input is still unary n and its domain and range both have the independently computed width v(n). -/
namespace OwfCommit.V19LengthProofEndpoint

open V19PadProofInput (Transform Input inputs sec wire)
open V19LengthProofSize (Size input exists_size)
open V19LengthProofField (square extract)
open V19LengthProofRead (initial)
open V19LengthProofGame (OneWay)
open V19PadProofNormalize (Secure normalized)
open V19FairTapeMachine (WidthCode)
open V19PooledInverterSynthesis (Polynomial)
open V19UniformInverter (inputWord ClassicalCode)
open V19UniformWordMachine (Machine)
open V19StackProofCompose (Outputs)
open V19RoutineProofCalc (Computes)
open V19RoutineProofFlush (fits_of_computes)
open V19RoutineProofRelease (machine)
open V19RoutineProofSlice (take)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

structure Instance where
  v : ℕ → ℕ
  program : WidthCode v
  small : Polynomial v
  increasing : StrictMono v
  cube : ∀ n, (n+1)^3 ≤ v n
  g : Transform v v
  evaluator : Machine
  total : ∀ n x, Outputs evaluator n (inputWord n x) (List.ofFn (g n x))
  secure : OneWay g

variable {d : ℕ → ℕ} {f : FunctionFamily d}

theorem compute (hf : Secure f) (W : WidthCode d) (S : Size d) :
    ∃ M : Machine, ∀ n x, Outputs M n (inputWord n x)
      (List.ofFn (square f (input S) S.output n x)) := by
  obtain ⟨C,h⟩ := hf.computable
  change ClassicalCode d at C
  change C.eval = f at h
  subst f
  obtain ⟨room,N,V⟩ := inputs S.small
  let data := fun x : Input S.v => initial (input S x.1) x.2
  have T : Computes sec wire (fun x => List.ofFn (data x)) :=
    (take room V N).output (fun x => (extract _ _).symm)
  have D := V19RoutineProofWidth.invoke W room N
  have A := V19HonestProofClassical.evaluate (v := data) C room T D
  have U := V19LengthProofGame.uniform S.output S.program
    (y := fun x : Input S.v => C.eval x.1 (data x)) room N A
  obtain ⟨M,ok⟩ := machine U (fits_of_computes U room)
  exact ⟨M,fun n x => ok ⟨n,x⟩⟩

theorem from_width (hf : Secure f) (W : WidthCode d) : Nonempty Instance := by
  obtain ⟨S⟩ := exists_size hf.outputLength
  obtain ⟨M,ok⟩ := compute hf W S
  exact ⟨⟨S.v,S.program,S.small,S.increasing,S.cube,square f (input S) S.output,M,ok,
    V19LengthProofGame.oneWay f (input S) S.output hf S.program⟩⟩

theorem length_preserving (hf : Secure f) : Nonempty Instance :=
  from_width (normalized hf).secure (normalized hf).code

end OwfCommit.V19LengthProofEndpoint
