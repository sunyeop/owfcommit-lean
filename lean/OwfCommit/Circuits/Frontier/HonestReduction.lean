import OwfCommit.Circuits.Frontier.HonestCommitment

/-!
# Compiling the honest NP reduction and graph interfaces

The public graph is computed on all statements. The order is computed
when translation succeeds, in particular on all valid witnesses. The
order and the proof of successful translation are absent from the circuit
input. The verifier reads arbitrary response words.
-/

namespace OwfCommit.FrontierCircuit.Honest

open UniformDirectedCompiler (Compiler field statementInput witnessInput)
open ArgumentReduction (Relation HasWitness)
open HamiltonianProtocol (Hamiltonian Contains IsCycle orderedCycle)
open CircuitHonest (Translation Parameters graphWord orderWord Send Respond Check
  Repetitions randomCount parameterWord replayWidth)
open WordAlgorithmCalc (Fits)
open WordAlgorithmGrowth (self const)
open WordAlgorithmJoin (digits)
open WordAlgorithmPair (pack pack_len)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 145000
set_option maxRecDepth 2450

variable {R : Relation} {D : Compiler R} {P : BitProtocol}

def publicSize (u : ℕ × Message) := u.1 + u.2.length
def proofSize (u : Parameters) := u.1 + u.2.1.length + u.2.2.length
def query (u : ℕ × Message) := pack u.1 u.2
def sampleSize (z : Translation D) := z.n + z.x.length + z.w.length

private theorem length_field (v : Message) : (field v).length = 2*v.length+1 := by
  induction v with
  | nil => rfl
  | cons a v h =>
    simp only [field,List.length_cons,h]
    omega

private theorem public_fit : Fits publicSize query := by
  apply ((self publicSize).add (const publicSize 1)).mono
  intro x
  rw [query,pack_len,publicSize,Nat.add_assoc]

private theorem statement_fit :
    Fits publicSize (fun x => statementInput x.1 x.2) := by
  apply (((const publicSize 2).mul (self publicSize)).add (const publicSize 1)).mono
  intro x
  simp only [statementInput,List.length_append,length_field,List.length_replicate,publicSize]
  omega

private theorem witness_fit :
    Fits proofSize (fun x => witnessInput x.1 x.2.1 x.2.2) := by
  apply (((const proofSize 2).mul (self proofSize)).add (const proofSize 2)).mono
  intro x
  simp only [witnessInput,statementInput,List.length_append,length_field,
    List.length_replicate,proofSize]
  omega

private theorem parameters_fit : Fits proofSize parameterWord := by
  apply (((const proofSize 2).mul (self proofSize)).add (const proofSize 2)).mono
  intro x
  rw [parameterWord,pack_len,List.length_append,GraphWire.frame_length,proofSize]
  omega

private theorem sample_fit : Fits (sampleSize (D := D)) Translation.input :=
  parameters_fit.restrict (fun z : Translation D => (z.n,z.x,z.w))

structure Reduction (D : Compiler R) where
  statement : Program publicSize (fun x => statementInput x.1 x.2)
    (fun x => D.toBinary.statement x.1 x.2)
  witness : Program proofSize (fun x => witnessInput x.1 x.2.1 x.2.2)
    (fun x => D.toBinary.witness x.1 x.2.1 x.2.2)
  graph : Program publicSize query
    (fun x => graphWord (D.toBinary.toReduction.target x.1 x.2))
  translate : Program sampleSize (Translation.input (D := D)) (fun z => orderWord z.order)

namespace Reduction

theorem compile (h : CircuitHonest.Reduction D) : Nonempty (Reduction D) := by
  obtain ⟨A,a⟩ := h.statement
  obtain ⟨B,b⟩ := h.witness
  obtain ⟨C,c⟩ := h.graph
  exact ⟨⟨Program.of_realizes statement_fit ⟨A,fun w => a w.1 w.2⟩,
    Program.of_realizes witness_fit ⟨B,fun w => b w.1 w.2.1 w.2.2⟩,
    Program.of_realizes public_fit ⟨C,fun w => c w.1 w.2⟩,
    Program.of_realizes sample_fit h.translate⟩⟩

variable (U : Reduction D)

theorem public_graph (n : ℕ) (x : Message) :
    U.graph.measure (n,x) = PMF.pure (graphWord (D.toBinary.toReduction.target n x)) ∧
    (¬ HasWitness R x → ¬ Hamiltonian (D.toBinary.toReduction.target n x).graph) :=
  ⟨U.graph.correct_law _,D.toBinary.toReduction.false_target n⟩

theorem witness_order (n : ℕ) {x w : Message} (h : R x w) :
    ∃ z : Translation D, z.n = n ∧ z.x = x ∧ z.w = w ∧
      U.translate.measure z = PMF.pure (orderWord z.order) ∧ IsCycle (orderedCycle z.order) ∧
      Contains (D.toBinary.toReduction.target z.n z.x).graph (orderedCycle z.order) := by
  obtain ⟨σ,ok,valid,inside⟩ := D.toBinary.toReduction.translate_valid n h
  exact ⟨⟨n,x,w,σ,ok⟩,rfl,rfl,rfl,U.translate.correct_law _,valid,inside⟩

end Reduction

abbrev Packet {X : Type} (u v : X → Message) := Program (fun x => (u x).length) u v

/-- Factor the record through the six operation types. This keeps
record projection generation independent of the reduction's evaluator. -/
structure Operations (P : BitProtocol) (D : Compiler R)
    (S A V Coins Width Replay : Type 1) where
  commitment : CommitmentCode P
  reduction : Reduction D
  send : S
  response : A
  verifier : V
  random : Coins
  width : Width
  replay : Replay

abbrev ArgumentCode (P : BitProtocol) (D : Compiler R) :=
  Operations P D
    (Packet (Send.input (P := P) (D := D)) Send.output)
    (Packet (Respond.input (P := P) (D := D)) Respond.output)
    (Packet (Check.input (D := D)) (Check.output P))
    (∀ a, Program publicSize query (digits (randomCount P D a)))
    (Program proofSize parameterWord (digits (replayWidth P D)))
    (Program Repetitions.size (Repetitions.input (P := P) (D := D)) Repetitions.output)

def Argument (P : BitProtocol) (D : Compiler R) : Prop := Nonempty (ArgumentCode P D)

theorem argument (h : CircuitHonest.Argument P D) : Argument P D := by
  obtain ⟨U⟩ := commitment h.commitment
  obtain ⟨G⟩ := Reduction.compile h.reduction
  exact ⟨⟨U,G,Program.of_realizes (self _) h.send,Program.of_realizes (self _) h.response,
    Program.of_realizes (self _) h.verifier,
    fun a => Program.of_realizes public_fit (h.random a),
    Program.of_realizes parameters_fit h.width,Program.of_bounded h.replay⟩⟩

end
end OwfCommit.FrontierCircuit.Honest
