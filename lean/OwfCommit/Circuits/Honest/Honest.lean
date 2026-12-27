import OwfCommit.Circuits.Honest.HonestBudget

/-!
# P-uniform honest circuits

The four commitment calls and the online graph interfaces each receive
only the arguments of that call. Separately, the replay circuits reproduce
the complete honest execution from its coins. Their total wire counts have
worst-case polynomial bounds in the original inputs, before encoding tapes.
-/

namespace OwfCommit.CircuitHonest

open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits)
open WordAlgorithmFields (fields)
open CircuitBoolean (Family)
open LengthNormalization (Secure)
open ProtocolConstructionEndpoint (protocol)
open UniformDirectedCompiler (Compiler)
open ArgumentReduction (Relation repeatedCheck)
open SimulatorCoinsBits (ranks decode)

set_option maxHeartbeats 240000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false

variable {R : Relation} {P : BitProtocol} {D : Compiler R} {m : ℕ → ℕ}
    {d : ℕ → ℕ} {f : FunctionFamily d}

/-- On a possibly partial input format, the specification is equivalent
to a total uniformly computed extension with the standard padded output. -/
theorem realizes_uniform {X : Type} {u v : X → Message} :
    Realizes u v ↔ ∃ F : Message → Message, CircuitBoolean.Uniform F ∧
      ∀ x, F (u x) = v x := by
  constructor
  · rintro ⟨A,h⟩
    exact ⟨evaluate A,(CircuitBoolean.uniform_iff _).mpr (evaluate_computable A),h⟩
  · rintro ⟨F,h,H⟩
    exact realizes_iff.mpr ((h.computes.restrict u).output H)

/-- A uniform family whose total number of wires is bounded in terms
of the original input size. -/
def Bounded {X : Type} (r : X → ℕ) (u v : X → Message) :=
  ∃ A : Family, (∀ x, evaluate A (u x) = v x) ∧
    Poly r (fun x => A.wireCount (u x).length)

theorem Bounded.realizes {X : Type} {r : X → ℕ} {u v : X → Message}
    (h : Bounded r u v) : Realizes u v := by
  obtain ⟨A,h,_⟩ := h
  exact ⟨A,h⟩

/-- A single family works for every joint distribution of the inputs
and every retained classical label, even if the coins are correlated. -/
theorem Bounded.law {X : Type} {r : X → ℕ} {u v : X → Message} (h : Bounded r u v) :
    ∃ A : Family, Poly r (fun x => A.wireCount (u x).length) ∧
      ∀ (α : Type) (label : X → α) (p : PMF X),
        p.map (fun x => (label x,evaluate A (u x))) = p.map (fun x => (label x,v x)) := by
  obtain ⟨A,a,b⟩ := h
  refine ⟨A,b,fun α label p => ?_⟩
  simp only [a]

theorem Width.polynomial {a : ℕ → ℕ} (h : Width a) : Poly id a :=
  WordAlgorithmJoin.size (ArgumentImplementationJobs.unary_room id) ((width_iff a).mp h)

theorem Honest.trialBudget (h : Honest P) :
    Bounded Trial.n (Trial.input (P := P)) Trial.output := by
  apply h.bit.2.budget
  exact (h.bit.1.polynomial.restrict (Trial.n (P := P))).mono (fun z => le_of_eq z.input_length)

theorem Honest.stringBudget (h : Honest P) (M : Width m) :
    Bounded Batch.n (Batch.input (P := P) (m := m)) Batch.output := by
  obtain ⟨W,a⟩ := h.strings m M
  apply a.budget
  exact (W.polynomial.restrict (Batch.n (P := P) (m := m))).mono (fun z => le_of_eq z.input_length)

theorem Trial.accepts (correct : PerfectlyCorrect P) (z : Trial P) :
    z.accepted = true :=
  correct z.n z.bit z.sender z.receiver

theorem Batch.accepts (correct : PerfectlyCorrect P) (z : Batch P m) :
    z.accepted = true := by
  rw [← z.all_eq]
  simp [Trial.accepts correct]

theorem Repetitions.accepts (correct : PerfectlyCorrect P) (q : Repetitions P D)
    (hw : R q.sample.x q.sample.w) :
    q.output = fields (fun i => wire (play q.sample (q.coins i))) ++ [true] := by
  have ok : repeatedCheck P q.sample.n
      (D.toBinary.toReduction.target q.sample.n q.sample.x).graph q.log = true :=
    D.toBinary.toReduction.repeated_perfectCompleteness P correct q.sample.n hw
      (fun i => (q.coins i).tapes) (fun i => (q.coins i).challenge)
  rw [Repetitions.output,ok,q.log_eq]
  rfl

/-- Exact classical graph implementation. The sender can be run before the
challenge. The verifier can check arbitrary raw messages. The witness order
is computed from the witness for every input where translation succeeds. -/
structure Argument (P : BitProtocol) (D : Compiler R) : Prop where
  commitment : Honest P
  reduction : Reduction D
  send : Realizes (Send.input (P := P) (D := D)) Send.output
  response : Realizes (Respond.input (P := P) (D := D)) Respond.output
  verifier : Realizes (Check.input (D := D)) (Check.output P)
  random : ∀ a, Realizes (fun w : ℕ × Message => WordAlgorithmPair.pack w.1 w.2)
    (digits (randomCount P D a))
  width : Realizes parameterWord (digits (replayWidth P D))
  replay : Bounded Repetitions.size (Repetitions.input (P := P) (D := D)) Repetitions.output

theorem argument (hf : Secure f) (C : Compiler R) : Argument (protocol hf) C := by
  obtain ⟨E⟩ := (ProtocolConstructionEndpoint.honest_efficiency_correctness_hiding hf).1
  exact ⟨honest hf,reduction C,Send.circuit E C,Respond.circuit E C,Check.circuit hf C,
    random (schedule hf) C,width (schedule hf) C,Repetitions.budget hf C⟩

/-- All valid witnesses are covered. The input to the circuit contains no
translated order, and the final bit is true for every fixed array of coins. -/
theorem Argument.complete (a : Argument P D) (correct : PerfectlyCorrect P) :
    ∃ A : Family, Poly (Repetitions.size (P := P) (D := D))
        (fun z => A.wireCount z.input.length) ∧
      ∀ n x w, R x w → ∃ z : Translation D, z.n = n ∧ z.x = x ∧ z.w = w ∧
        ∀ q : Repetitions P D, q.sample = z →
          evaluate A q.input = fields (fun i => wire (play q.sample (q.coins i))) ++ [true] := by
  obtain ⟨A,run,b⟩ := a.replay
  refine ⟨A,b,fun n x w hw => ?_⟩
  obtain ⟨π,hπ,_,_⟩ := D.toBinary.toReduction.translate_valid n hw
  refine ⟨⟨n,x,w,π,hπ⟩,rfl,rfl,rfl,fun q eq => (run q).trans (q.accepts correct ?_)⟩
  rw [eq]
  exact hw

/-- Postprocessing uniform rank bits implements the prescribed permutation
law, including all exceptional paths of the bounded sampler. -/
theorem sampler {n h : ℕ} {α : Type} (g : HamiltonianProtocol.Relabeling h → α) :
    (PMF.uniformOfFintype (Bits (ranks n h))).map (fun b => g (decode n h b)) =
      (PermutationDecoder.fromBits h n).map g := by
  rw [← SimulatorCoinsBits.decode_law,PMF.map_comp]
  rfl

end OwfCommit.CircuitHonest
