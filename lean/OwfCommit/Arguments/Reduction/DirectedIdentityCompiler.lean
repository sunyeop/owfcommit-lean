import OwfCommit.Arguments.Reduction.UniformDirectedCompiler

/-! On a directed Hamiltonian statement, the upstream stage simply
copies the indicated field. One fixed table suffices for both outputs. -/
namespace OwfCommit.DirectedIdentityCompiler

open ArgumentReduction DirectedHamiltonian UniformWordMachine UniformDirectedCompiler

private def reader : Program :=
  ⟨0,4,#v[.pop 0 4 4 1,.pop 0 4 2 3,.emit false 0,.emit true 0,.halt]⟩

private def state (q : Fin 5) (input : Message) : Config reader := ⟨q,#v[input]⟩

private theorem consume (xs t : Message) :
    reader.eval (3*xs.length+2) (state 0 (field xs ++ t)) = some ⟨xs,3*xs.length+2⟩ := by
  induction xs with
  | nil => rfl
  | cons bit xs ih =>
    let rest := field xs ++ t
    rw [List.length_cons,show 3*(xs.length+1)+2 = (3*xs.length+2)+1+1+1 by omega]
    cases bit
    · change (((reader.eval (3*xs.length+2) (state 0 rest)).map (Result.prepend (some false))).map
        (Result.prepend none)).map (Result.prepend none) = _
      rw [show reader.eval (3*xs.length+2) (state 0 rest) = _ from ih]
      rfl
    · change (((reader.eval (3*xs.length+2) (state 0 rest)).map (Result.prepend (some true))).map
        (Result.prepend none)).map (Result.prepend none) = _
      rw [show reader.eval (3*xs.length+2) (state 0 rest) = _ from ih]
      rfl

def machine : Machine := ⟨reader,3,1⟩

theorem read_field (size : ℕ) (x tail : Message) (fits : x.length ≤ size) :
    machine.run size (field x ++ tail) = some ⟨x,3*x.length+2⟩ := by
  apply reader.run_more_fuel (fuel := 3*x.length+2)
  · exact consume x tail
  · change 3*x.length+2 ≤ 3*(size+1)^1
    rw [pow_one]
    omega

def compiler : Compiler relation where
  statements := machine
  witnesses := machine
  statementsHalt n x := by
    rw [statementInput,read_field (n+x.length) x _ (by omega)]
    rfl
  witnessesHalt n x w := by
    rw [witnessInput,read_field (n+x.length+w.length) w _ (by omega)]
    rfl
  reflect n x := by
    simp only [OwfCommit.UniformDirectedCompiler.result,statementInput,
      read_field (n+x.length) x _ (by omega),Option.getD_some]
    exact id
  preserve n x w := by
    simp only [OwfCommit.UniformDirectedCompiler.result,witnessInput,
      read_field (n+x.length+w.length) w _ (by omega),statementInput,
      read_field (n+x.length) x _ (by omega),Option.getD_some]
    exact id

@[simp] theorem statement_eq (n : ℕ) (x : Message) : compiler.toBinary.statement n x = x := by
  have h := statement_run compiler n x
  rw [show compiler.statements = machine from rfl,statementInput,read_field _ x _ (by omega)] at h
  exact (congrArg Result.output (Option.some.inj h)).symm

@[simp] theorem witness_eq (n : ℕ) (x w : Message) : compiler.toBinary.witness n x w = w := by
  have h := witness_run compiler n x w
  rw [show compiler.witnesses = machine from rfl,witnessInput,read_field _ w _ (by omega)] at h
  exact (congrArg Result.output (Option.some.inj h)).symm

theorem target_eq (n : ℕ) (x : Message) : compiler.toBinary.toReduction.target n x = reduction.target n x := by
  change reduction.target n (compiler.toBinary.statement n x) = _
  rw [statement_eq]

end OwfCommit.DirectedIdentityCompiler
