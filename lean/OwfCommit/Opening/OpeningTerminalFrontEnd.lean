import OwfCommit.Arguments.Graph.DirectedHamiltonian
import OwfCommit.Model.SemanticUniformity

/-! The abstract directed compiler's clock bounds alone do not produce
a fixed machine for the graph controller's upstream statement encoder. -/
namespace OwfCommit.OpeningTerminalFrontEnd

open ArgumentReduction DirectedHamiltonian Filter UniformWordMachine

private def emptyWord (b : Bool) : Message :=
  encodeGraph (k := b.toNat) (fun _ _ => false)

private theorem emptyWord_no_witness (b : Bool) : ¬ HasWitness relation (emptyWord b) := by
  rintro ⟨w,h⟩
  unfold relation emptyWord at h
  rw [decodeGraph_encodeGraph] at h
  change (decodeOrder b.toNat w).elim False (DirectedCycle (fun _ _ => false)) at h
  cases hd : decodeOrder b.toNat w with
  | none =>
    rw [hd] at h
    exact h
  | some π =>
    rw [hd] at h
    exact Bool.false_ne_true (h 0)

private def front (choose : ℕ → Bool) : BinaryCompiler (fun _ _ => False) where
  statement n _ := emptyWord (choose n)
  witness _ _ _ := []
  statementTime _ _ := 0
  witnessTime _ _ _ := 0
  statementBound := by
    refine ⟨7,1,fun n x => ?_⟩
    cases choose n <;> simp [emptyWord,encodeGraph] <;> omega
  witnessBound := by
    refine ⟨7,1,fun n x w => ?_⟩
    cases choose n <;> simp [emptyWord,encodeGraph] <;> omega
  reflect n _ h := (emptyWord_no_witness (choose n) h).elim
  preserve _ _ _ h := h.elim

def statementOutput (input : ℕ → Message) (M : Machine) (n : ℕ) : Option Message :=
  (M.run n (input n)).map Result.output

/-- Even for the empty relation and the empty input statement, an
admissible directed compiler can disagree with every fixed classical
transducer at arbitrarily large lengths. Both graphs are fixed constants. -/
theorem exists_front_without_machine (input : ℕ → Message) :
    ∃ C : BinaryCompiler (fun _ _ => False), ∀ M : Machine,
      ∃ᶠ n in atTop, statementOutput input M n ≠ some (C.statement n []) := by
  classical
  let _ := SemanticUniformity.machine_countable
  let _ : Nonempty Machine := ⟨copyMachine⟩
  obtain ⟨enum,onto⟩ := exists_surjective_nat Machine
  let choose (n : ℕ) := decide (statementOutput input (enum (Nat.unpair n).1) n = some (emptyWord false))
  refine ⟨front choose,?_⟩
  intro M
  obtain ⟨i,rfl⟩ := onto M
  apply frequently_atTop.mpr
  intro lower
  let n := Nat.pair i lower
  refine ⟨n,Nat.right_le_pair i lower,?_⟩
  change statementOutput input (enum i) n ≠ some (emptyWord (choose n))
  have first : (Nat.unpair n).1 = i := by simp [n]
  by_cases h : statementOutput input (enum i) n = some (emptyWord false)
  · rw [h,show choose n = true by simp [choose,first,h]]
    decide
  · rw [show choose n = false by simp [choose,first,h]]
    exact h

private theorem front_vertices (choose : ℕ → Bool) (n : ℕ) :
    ((front choose).toReduction.target n []).vertices = Expanded (choose n).toNat := by
  change Expanded (decodeGraph (emptyWord (choose n))).1 = _
  rw [emptyWord,decodeGraph_encodeGraph]

/-- For any fixed decoder of the emitted word, the same abstract
interface admits a compiler whose target graph vertex count defeats
every fixed transducer at arbitrarily large lengths. -/
theorem exists_front_without_vertex_decoder (input : ℕ → Message) (decode : ℕ → Message → ℕ) :
    ∃ C : BinaryCompiler (fun _ _ => False), ∀ M : Machine,
      ∃ᶠ n in atTop,
        (statementOutput input M n).map (decode n) ≠ some ((C.toReduction.target n []).vertices) := by
  classical
  let _ := SemanticUniformity.machine_countable
  let _ : Nonempty Machine := ⟨copyMachine⟩
  obtain ⟨enum,onto⟩ := exists_surjective_nat Machine
  let predicts (M : Machine) (n : ℕ) := (statementOutput input M n).map (decode n)
  let choose (n : ℕ) := decide (predicts (enum (Nat.unpair n).1) n = some (Expanded 0))
  refine ⟨front choose,?_⟩
  intro M
  obtain ⟨i,rfl⟩ := onto M
  apply frequently_atTop.mpr
  intro lower
  let n := Nat.pair i lower
  refine ⟨n,Nat.right_le_pair i lower,?_⟩
  rw [front_vertices]
  change predicts (enum i) n ≠ some (Expanded (choose n).toNat)
  have first : (Nat.unpair n).1 = i := by simp [n]
  by_cases h : predicts (enum i) n = some (Expanded 0)
  · rw [h,show choose n = true by simp [choose,first,h]]
    decide
  · rw [show choose n = false by simp [choose,first,h]]
    exact h

end OwfCommit.OpeningTerminalFrontEnd
