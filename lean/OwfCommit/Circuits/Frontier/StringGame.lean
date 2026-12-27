import OwfCommit.Circuits.Frontier.StringControl

/-!
# Sequential string games with Frontier gates

A round measures only the new suffix. The final operations apply the
Frontier unitaries to the retained state and to the acceptance projector.
The comparison preserves the full joint law and the signed gap at each
size, even when the length schedule has no generator.
-/
namespace OwfCommit.FrontierCircuit.Strings

open CircuitStringCommitment (Sender Result Budget)
open WordAlgorithmGrowth (Poly)
open LengthNormalization (Secure)
open ProtocolConstructionEndpoint (protocol)
open Matrix ClassicalInteraction
open CHVStartupWirePadding (pairBasis)
open ProverInitializationWord (position)
open Cslib.Quantum (Circuit)
open ProverInstruments (State)
open SharedOpening (blankState)
open StringCommitment (Row Tape Generated)
open NPStreamGraphScore (scoreMean)
open EdgeDephasing (selectionProjector)
open scoped Classical ComplexOrder ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 2200

variable {p e : ℕ}

/-- Matrix entries of a branch with measured suffix i. The input suffix
is zero and no input wire of the private memory is measured. -/
def slice (C : Circuit (p+e)) (i : Fin (2^e)) : Operator (2^p) :=
  fun a b => operator C (position p i a) (position p (e := e) 0 b)

theorem slice_eq (C : CircuitGates.Circuit (p+e)) (i : Fin (2^e)) :
    slice (placedArray C) i = CircuitStringCommitment.slice C i := by
  unfold slice CircuitStringCommitment.slice
  rw [(placedArray_exact C).2.2]

def observe (C : CircuitGates.Circuit (p+e)) : Instrument (Fin (2^e)) (2^p) where
  rank _ := 1
  kraus i _ := slice (placedArray C) i
  complete := by
    simpa only [slice_eq,Finset.sum_const,Fintype.card_fin,Finset.card_univ,one_smul] using
      CircuitStringCommitment.complete C

theorem observe_eq (C : CircuitGates.Circuit (p+e)) :
    observe C = CircuitStringCommitment.observe C := by
  simp only [observe,CircuitStringCommitment.observe,slice_eq]

theorem branch (C : CircuitGates.Circuit (p+e)) (i : Fin (2^e)) {r : ℕ}
    (ρ : JointOperator (2^p) r) :
    (observe C).branch i ρ =
      let K := extendReference (2^p) r (slice (placedArray C) i)
      K * ρ * Kᴴ := by
  rw [observe_eq,slice_eq]
  exact CircuitStringCommitment.branch C i ρ

variable {m : ℕ → ℕ} (P : BitProtocol) (A : Sender m) (n : ℕ)

def issue (h : Transcript) (c : Message) (ρ : State (2^A.width n)) :
    PMF ((Message × Message) × State (2^A.width n)) :=
  (PreKeyInstrument.measured (observe (A.send n h c)) ρ).map fun y =>
    (A.report n h c y.1,y.2)

/-- During a session the receiver sees its current exchange alone.
The sender also receives the prefix from every earlier session. -/
def play (x : Result A n) (r : Tape P n) : ℕ → PMF (Result A n)
  | 0 => PMF.pure (([],x.1.2),x.2)
  | j+1 => (play x r j).bind fun y =>
      (issue A n (x.1.1 ++ y.1.1) y.1.2 y.2).map fun z =>
        ((y.1.1 ++ [(z.1.1,P.reply n r y.1.1 z.1.1)],z.1.2),z.2)

def batch (x : Result A n) : ℕ → PMF (Result A n)
  | 0 => PMF.pure x
  | k+1 => (batch x k).bind fun y =>
      (PMF.uniformOfFintype (Tape P n)).bind fun r =>
        (play P A n y r (P.rounds n)).map fun z =>
          ((y.1.1 ++ z.1.1,z.1.2),z.2)

def committed : PMF (Result A n) := batch P A n (([],[]),blankState 0) (m n)

theorem issue_eq (h : Transcript) (c : Message) (ρ : State (2^A.width n)) :
    issue A n h c ρ = CircuitStringCommitment.issue A n h c ρ := by
  rw [issue,observe_eq]
  rfl

theorem play_eq (x : Result A n) (r : Tape P n) (j : ℕ) :
    play P A n x r j = CircuitStringCommitment.play P A n x r j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [play,CircuitStringCommitment.play,ih,issue_eq]

theorem batch_eq (x : Result A n) (k : ℕ) :
    batch P A n x k = CircuitStringCommitment.batch P A n x k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [batch,CircuitStringCommitment.batch,ih,play_eq]

theorem committed_eq : committed P A n = CircuitStringCommitment.committed P A n :=
  batch_eq P A n _ _

open private OwfCommit.ResponseMeasurement.proj_pos
  OwfCommit.ResponseMeasurement.proj_complement from OwfCommit.Quantum.ResponseMeasurement

/-- The randomized history has already been fixed at this point.
Use identical acceptance and witness labels in both games. -/
def trial (x : Result A n) : StringOpening.Test (m n) where
  dim := 2^A.width n
  transcript i _ := StringCommitment.slot P n i.val x.1.1
  bit i a := (A.opening n x.1.1 x.1.2 a i).1
  witness i a := (A.opening n x.1.1 x.1.2 a i).2
  state := (operator (placedArray (A.prepare n x.1.1 x.1.2))) * x.2.density * (operator (placedArray (A.prepare n x.1.1 x.1.2)))ᴴ
  effect := (operator (placedArray (A.read n x.1.1 x.1.2)))ᴴ * selectionProjector (A.accept n x.1.1 x.1.2) *
    (operator (placedArray (A.read n x.1.1 x.1.2)))
  state_pos := x.2.positive.mul_mul_conjTranspose_same _
  trace_le_one := by
    rw [Matrix.trace_mul_cycle,Simulation.gram,Matrix.one_mul,x.2.normalized]
    simp
  effect_pos := (OwfCommit.ResponseMeasurement.proj_pos _).conjTranspose_mul_mul_same _
  effect_le_one := by
    have h := (OwfCommit.ResponseMeasurement.proj_complement
      (A.accept n x.1.1 x.1.2)).conjTranspose_mul_mul_same (operator (placedArray (A.read n x.1.1 x.1.2)))
    simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Simulation.gram] using h
  classical_state _ _ _ ne := (ne rfl).elim
  classical_effect _ _ _ ne := (ne rfl).elim

theorem trial_eq (x : Result A n) : trial P A n x = CircuitStringCommitment.trial P A n x := by
  simp only [trial,CircuitStringCommitment.trial,(placedArray_exact _).2.2]

def gap : ℝ := scoreMean (committed P A n) fun x => (trial P A n x).signedGap P n

theorem gap_eq : gap P A n = CircuitStringCommitment.gap P A n := by
  simp only [gap,committed_eq,trial_eq,CircuitStringCommitment.gap]

theorem machine (a : Uniform A) :
    committed P A n = StringCommitment.committed P A.compile n ∧
    gap P A n = StringCommitment.gap P A.compile n := by
  have u := ((uniform_iff A).mp a).uniform
  exact ⟨(committed_eq _ _ _).trans (CircuitStringCommitment.committed_eq P A n u),
    (gap_eq _ _ _).trans (CircuitStringCommitment.gap_eq P A n u)⟩

def Binding (P : BitProtocol) (m : ℕ → ℕ) : Prop :=
  ∀ A : Sender m, Uniform A → Negligible (fun n => ENNReal.ofReal |gap P A n|)

theorem binding_iff (P : BitProtocol) (m : ℕ → ℕ) : Binding P m ↔ StringCommitment.Binding P m := by
  rw [← CircuitStringCommitment.nand_binding_iff]
  simp only [Binding,CircuitStringCommitment.NandBinding,uniform_iff,gap_eq]

theorem budget {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f)
    (h : Poly id m) (a : Uniform A) : Budget (protocol hf) A :=
  CircuitStringCommitment.fixed_budget (StringCommitment.public_protocol hf) ((uniform_iff A).mp a) h

end
end OwfCommit.FrontierCircuit.Strings
