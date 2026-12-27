import OwfCommit.Circuits.GateLists.GatesStringModel
import OwfCommit.Strings.Security
import OwfCommit.Strings.Split

/-!
# Exact simulation of the sequential string experiment

The sender keeps the conditional private state after measuring a fresh
suffix. The next mask may depend on the entire classical history and the
updated private control. Receiver coins are fresh in each session.
Verification precedes the optional dephasing of the whole message.
-/
namespace OwfCommit.CircuitStringCommitment

open Matrix ClassicalInteraction
open CHVStartupWirePadding (pairBasis)
open ProverInitializationWord (position)
open CircuitGates (Circuit)
open PreKeyInstrument (measured)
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
  fun a b => C.matrix (position p i a) (position p (e := e) 0 b)

theorem complete (C : Circuit (p+e)) : ∑ i : Fin (2^e), (slice C i)ᴴ * slice C i = 1 := by
  ext a b : 1
  let z := position p (e := e) 0
  have column := congrArg (fun T : Operator (2^(p+e)) => T (z a) (z b)) C.gram
  change (C.matrixᴴ * C.matrix) (z a) (z b) = (1 : Operator (2^(p+e))) (z a) (z b) at column
  simp only [Matrix.mul_apply,Matrix.one_apply,z.injective.eq_iff] at column
  rw [Matrix.sum_apply,Matrix.one_apply,← column]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,slice]
  rw [Finset.sum_comm,← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (pairBasis p e) _ _ (fun _ => rfl)

def observe (C : Circuit (p+e)) : Instrument (Fin (2^e)) (2^p) where
  rank _ := 1
  kraus i _ := slice C i
  complete := by simpa only [Finset.sum_const,Fintype.card_fin,Finset.card_univ,one_smul] using
    (complete C)

theorem branch (C : Circuit (p+e)) (i : Fin (2^e)) {r : ℕ} (ρ : JointOperator (2^p) r) :
    (observe C).branch i ρ =
      let K := extendReference (2^p) r (slice C i)
      K * ρ * Kᴴ := by
  simp [observe,Instrument.branch]

open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors

theorem slice_eq (C : Circuit (p+e)) (i : Fin (2^e)) :
    slice C i = MeasuredGateError.kraus (2^p) (2^e)
      (ArgumentImplementationBlock.word p e C.word).columns i := by
  ext a b : 1
  rw [ProverInitializationWord.columns,OwfCommit.NativeResponseSectors.multiply_insert,C.exact_run]
  rfl

/-- Equality of instruments includes every branch, even zero-weight ones.
It holds before either an initial state or an external reference is chosen. -/
theorem observe_eq (C : Circuit (p+e)) :
    observe C = ProverInitializationScript.probe (ArgumentImplementationBlock.word p e C.word) := by
  have eq : (fun i : Fin (2^e) => fun _ : Fin 1 => slice C i) =
      (fun i : Fin (2^e) => fun _ : Fin 1 =>
        MeasuredGateError.kraus (2^p) (2^e) (ArgumentImplementationBlock.word p e C.word).columns i) :=
    funext fun i => funext fun _ => slice_eq C i
  dsimp only [observe,ProverInitializationScript.probe,SharedOpening.Word.record,MeasuredGateError.action]
  congr 1

variable {m : ℕ → ℕ} (P : BitProtocol) (A : Sender m) (n : ℕ)

abbrev Result (A : Sender m) (n : ℕ) := Row × State (2^A.width n)

def issue (h : Transcript) (c : Message) (ρ : State (2^A.width n)) :
    PMF ((Message × Message) × State (2^A.width n)) :=
  (measured (observe (A.send n h c)) ρ).map fun y => (A.report n h c y.1,y.2)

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

theorem issue_eq (a : Uniform A) (h : Transcript) (c : Message) (ρ : State (2^A.width n)) :
    issue A n h c ρ = (StringCommitment.issue P A.compile n h c).run 1 ρ := by
  have fits : A.env n h c ≤ StringCommitment.space P A.compile n :=
    (a.env n h c).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  rw [issue,observe_eq,StringCommitment.issue,ProverInitializationScript.Script.call_run _ _ fits]
  rfl

theorem play_eq (a : Uniform A) (x : Result A n) (r : Tape P n) (j : ℕ) :
    play P A n x r j = StringCommitment.current P A.compile n j x r := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [play,StringCommitment.current_next,ih]
    apply congrArg (PMF.bind _)
    funext y
    rw [issue_eq P A n a]
    rfl

theorem batch_eq (a : Uniform A) (x : Result A n) (k : ℕ) :
    batch P A n x k = StringCommitment.batch P A.compile n k x := by
  induction k with
  | zero => exact (ProverInitializationScript.Script.loop_run_zero ..).symm
  | succ k ih =>
    rw [batch,StringCommitment.batch_succ,ih]
    apply congrArg (PMF.bind _)
    funext y
    rw [StringCommitment.session_run]
    apply congrArg (PMF.bind _)
    funext r
    rw [play_eq P A n a]
    rfl

/-- Exact joint distribution on all messages, the final control and the
retained conditional density matrix. -/
theorem committed_eq (a : Uniform A) :
    committed P A n = StringCommitment.committed P A.compile n :=
  batch_eq P A n a _ _

open private OwfCommit.ResponseMeasurement.proj_pos
  OwfCommit.ResponseMeasurement.proj_complement from OwfCommit.Quantum.ResponseMeasurement

/-- The randomized history has already been fixed at this point.
Use identical acceptance and witness labels in both games. -/
def trial (x : Result A n) : StringOpening.Test (m n) where
  dim := 2^A.width n
  transcript i _ := StringCommitment.slot P n i.val x.1.1
  bit i a := (A.opening n x.1.1 x.1.2 a i).1
  witness i a := (A.opening n x.1.1 x.1.2 a i).2
  state := (A.prepare n x.1.1 x.1.2).matrix * x.2.density * (A.prepare n x.1.1 x.1.2).matrixᴴ
  effect := (A.read n x.1.1 x.1.2).matrixᴴ * selectionProjector (A.accept n x.1.1 x.1.2) *
    (A.read n x.1.1 x.1.2).matrix
  state_pos := x.2.positive.mul_mul_conjTranspose_same _
  trace_le_one := by
    rw [Matrix.trace_mul_cycle,Circuit.gram,Matrix.one_mul,x.2.normalized]
    simp
  effect_pos := (OwfCommit.ResponseMeasurement.proj_pos _).conjTranspose_mul_mul_same _
  effect_le_one := by
    have h := (OwfCommit.ResponseMeasurement.proj_complement
      (A.accept n x.1.1 x.1.2)).conjTranspose_mul_mul_same (A.read n x.1.1 x.1.2).matrix
    simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Circuit.gram] using h
  classical_state _ _ _ ne := (ne rfl).elim
  classical_effect _ _ _ ne := (ne rfl).elim

theorem trial_eq (x : Result A n) :
    trial P A n x = StringCommitment.test P A.compile n x.1 x.2 := by
  unfold trial StringCommitment.test
  simp only [Sender.compile,Circuit.exact_run,CHVBranchTransport.embed,StringCommitment.outputs]

def gap : ℝ := scoreMean (committed P A n) fun x => (trial P A n x).signedGap P n

theorem gap_eq (a : Uniform A) : gap P A n = StringCommitment.gap P A.compile n := by
  simp only [gap,StringCommitment.gap,committed_eq P A n a,trial_eq]
  rfl

def Binding (P : BitProtocol) (m : ℕ → ℕ) : Prop :=
  ∀ A : Sender m, Uniform A → Negligible (fun n => ENNReal.ofReal |gap P A n|)

/-- Quantifying over all uniform local controls and quantifying over
uniform addressed streams give the same binding property. -/
theorem binding_iff (P : BitProtocol) (m : ℕ → ℕ) : Binding P m ↔ StringCommitment.Binding P m := by
  constructor
  · intro h B b
    have test := h (install B) (uniform_install b)
    simpa only [gap_eq P (install B) _ (uniform_install b),compile_install] using test
  · intro h A a
    simpa only [gap_eq P A _ a] using h A.compile a.compile

theorem binding {d : ℕ → ℕ} {f : FunctionFamily d}
    (hf : LengthNormalization.Secure f) (M : Generated m) :
    Binding (ProtocolConstructionEndpoint.protocol hf) m :=
  (binding_iff _ _).2 (StringCommitment.security_of_generated_length hf M).2.2

end
end OwfCommit.CircuitStringCommitment
