import OwfCommit.Arguments.Reduction.UniformDirectedCompiler
import OwfCommit.Simulation.VerifierInput.Report

/-! Adapt word routines to the two input formats of the directed compiler.
The size suffix remains available to the parser. The statement routine
receives the statement alone and the witness routine receives the pair in
statement, witness order. -/
namespace OwfCommit.Sat

open ArgumentReduction (Relation HasWitness)
open DirectedHamiltonian (relation)
open UniformDirectedCompiler (Compiler field statementInput witnessInput result)
open UniformWordMachine (Machine)
open StackProgramCode (Word)
open StackProgramCompose (Outputs)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmRelease (machine)
open WordAlgorithmSlice (joinWords)
open SharedOpening (reportFields)
set_option maxHeartbeats 600000

private theorem field_length (x : Message) : (field x).length = 2*x.length+1 := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    simp only [field,List.length_cons,ih]
    omega

private theorem field_read (x tail : Message) : reportFields (field x ++ tail) = some (x,tail) := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [field,reportFields,ih]

private theorem unpack {X : Type} {r : X → ℕ} {u x tail : X → Word}
    (input : Fits r u) (V : Computes r u (fun i => field (x i) ++ tail i)) :
    Computes r u x ∧ Computes r u tail := by
  apply WordAlgorithmScan.project input
  apply (VerifierInputReport.parse input V).output
  intro i
  rw [field_read]
  rfl

private theorem ran {M : Machine} {n : ℕ} {u v : Word} (h : Outputs M n u v) :
    (M.run n u).isSome = true ∧ (result M n u).output = v := by
  obtain ⟨a,e,rfl⟩ := h
  simp [result,e]

private theorem statements {f : Message → Message}
    (F : Computes (fun x : Message => x.length) id f) :
    ∃ M : Machine, ∀ n x, (M.run (n+x.length) (statementInput n x)).isSome = true ∧
      (result M (n+x.length) (statementInput n x)).output = f x := by
  let scale (p : ℕ × Message) := p.1 + p.2.length
  let wire (p : ℕ × Message) := statementInput p.1 p.2
  have input : Fits scale wire := by
    apply (((const scale 2).mul (self scale)).add (const scale 1)).mono
    intro p
    simp only [scale,wire,statementInput,List.length_append,field_length,List.length_replicate]
    omega
  have text := (unpack (x := Prod.snd) (tail := fun p => List.replicate p.1 true)
    input (identity scale wire)).1
  have run := text.compose (f := Prod.snd) F
    ((self scale).mono (fun p => Nat.le_add_left ..))
  obtain ⟨M,H⟩ := machine run (fits_of_computes run input)
  exact ⟨M,fun n x => ran (H (n,x))⟩

private theorem witnesses {g : Message → Message → Message}
    (G : Computes (fun p : Message × Message => p.1.length+p.2.length)
      (fun p => joinWords p.1 p.2) (fun p => g p.1 p.2)) :
    ∃ M : Machine, ∀ n x w, (M.run (n+x.length+w.length) (witnessInput n x w)).isSome = true ∧
      (result M (n+x.length+w.length) (witnessInput n x w)).output = g x w := by
  let scale (p : ℕ × Message × Message) := p.1 + p.2.1.length + p.2.2.length
  let wire (p : ℕ × Message × Message) := witnessInput p.1 p.2.1 p.2.2
  have input : Fits scale wire := by
    apply (((const scale 2).mul (self scale)).add (const scale 2)).mono
    intro p
    simp only [scale,wire,witnessInput,statementInput,List.length_append,field_length,
      List.length_replicate]
    omega
  obtain ⟨proof,rest⟩ := unpack (X := ℕ × Message × Message) (x := fun p => p.2.2)
    (tail := fun p => statementInput p.1 p.2.1) input (identity scale wire)
  have text := (unpack (X := ℕ × Message × Message) (x := fun p => p.2.1)
    (tail := fun p => List.replicate p.1 true) input rest).1
  have pair := WordAlgorithmSlice.join input text proof
  have run := pair.compose (f := Prod.snd) G
    ((self scale).mono (fun p => by simp only [scale]; omega))
  obtain ⟨M,H⟩ := machine run (fits_of_computes run input)
  exact ⟨M,fun n x w => ran (H (n,x,w))⟩

variable {R : Relation} (f : Message → Message) (g : Message → Message → Message)
    (F : Computes (fun x : Message => x.length) id f)
    (G : Computes (fun p : Message × Message => p.1.length+p.2.length)
      (fun p => joinWords p.1 p.2) (fun p => g p.1 p.2))
    (back : ∀ x, HasWitness relation (f x) → HasWitness R x)
    (go : ∀ x w, R x w → relation (f x) (g x w))

include F G back go

theorem machines_exact : ∃ C : Compiler R, (∀ n x, C.toBinary.statement n x = f x) ∧
    (∀ n x w, C.toBinary.witness n x w = g x w) := by
  obtain ⟨S,hs⟩ := statements F
  obtain ⟨T,ht⟩ := witnesses G
  refine ⟨⟨S,T,fun n x => (hs n x).1,fun n x w => (ht n x w).1,?_,?_⟩,
    fun n x => (hs n x).2,fun n x w => (ht n x w).2⟩
  · intro n x
    rw [(hs n x).2]
    exact back x
  · intro n x w
    rw [(hs n x).2,(ht n x w).2]
    exact go x w

theorem machines : Nonempty (Compiler R) := by
  obtain ⟨C,_⟩ := machines_exact f g F G back go
  exact ⟨C⟩

end OwfCommit.Sat
