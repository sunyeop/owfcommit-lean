import OwfCommit.Extraction.SenderMemory.Sign
import OwfCommit.Extraction.SenderMemory.Cast
import OwfCommit.Extraction.SenderMemory.Physical
import OwfCommit.Arguments.Implementation.Grow

/-! The measured operations after a share-sector observation.
All registers of the read word remain coherent between the forward
and inverse runs. The sign processor uses fresh clean qubits. -/
namespace OwfCommit.SenderMemoryReflect
open FiniteGateSet SimulatorCost Matrix
open SenderMemorySign (law)
open SenderMemoryCast (asWord)
open ProverInitializationWord (position)
open MeasuredProgramLocal (block)
open SharedOpening (Word)
open VerifierInputWalk (Steps)
open CHVStartupWirePadding (pairBasis pairBasis_apply padWord run_pad_entry)
open PhaseProbeLoad (blank)
open RowSynthesisMoments (phase)
open ArgumentImplementationPad (original)
local notation "ins" => ProverResponseLaw.insert
open CoherentSimulationPad (zeros unzero)
open private OwfCommit.NativeResponseSectors.multiply_insert OwfCommit.NativeResponseSectors.insert_mul_entry
  OwfCommit.NativeResponseSectors.insert_mul_outside from OwfCommit.Extraction.NativeResponseSectors
open private OwfCommit.OpeningCommonLayoutPadding.inner_product
  OwfCommit.OpeningCommonLayoutPadding.castWord_entry
  OwfCommit.OpeningCommonLayoutPadding.castWord from OwfCommit.Opening.OpeningCommonLayoutPadding
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {p q t : ℕ}

def index (p q : ℕ) : Fin (2^p * 2^q) ≃ Fin (2^(p+q)) :=
  finProdFinEquiv.symm.trans (pairBasis p q)

theorem coord (i : Fin (2^p * 2^q)) : index p q i = Fin.cast (pow_add 2 p q).symm i := by
  obtain ⟨⟨x,y⟩,rfl⟩ := finProdFinEquiv.surjective i
  simp only [index,Equiv.trans_apply,Equiv.symm_apply_apply]
  exact (OwfCommit.OpeningCommonLayoutPadding.inner_product p q x y).symm

def embed (p q t : ℕ) : Fin (2^p * 2^q) ↪ Fin (2^(p+q+t)) :=
  (index p q).toEmbedding.trans (position (p+q) (e := t) 0)

def label (p q : ℕ) (i : Fin (2^p * 2^q)) := (basis _).symm (index p q i)

theorem embed_eq (i : Fin (2^p * 2^q)) :
    embed p q t i = basis _ (blank (label p q i) t) := by
  change pairBasis _ _ (index p q i,0) = _
  rw [pairBasis_apply,unzero]
  rfl

variable (W : Word (2^p) (2^p))

theorem forward (t : ℕ) :
    run (padWord t (original W)) * ins (embed p W.env t) =
      ins (embed p W.env t) * run W.gates := by
  ext i j : 1
  obtain ⟨⟨a,b⟩,rfl⟩ := (pairBasis (p+W.env) t).surjective i
  obtain ⟨l,rfl⟩ := (index p W.env).surjective a
  rw [OwfCommit.NativeResponseSectors.multiply_insert]
  change run (padWord t (original W)) _ (pairBasis _ _ (index p W.env j,0)) = _
  rw [run_pad_entry]
  by_cases h : b = 0
  · subst b
    rw [ite_eq_left rfl,coord,coord,original,
      OwfCommit.OpeningCommonLayoutPadding.castWord_entry]
    rw [← coord]
    exact (OwfCommit.NativeResponseSectors.insert_mul_entry (run W.gates) (embed p W.env t) l j).symm
  · rw [ite_eq_right h]
    symm
    apply OwfCommit.NativeResponseSectors.insert_mul_outside
    rintro ⟨s,e⟩
    exact h (congrArg Prod.snd ((pairBasis _ _).injective e.symm))

theorem backward_step (t : ℕ) :
    run (backward (padWord t (original W))) * ins (embed p W.env t) =
      ins (embed p W.env t) * (run W.gates)ᴴ := by
  have L := run_unitary (backward (padWord t (original W)))
  rw [run_backward,conjTranspose_conjTranspose] at L
  have E := congrArg (fun M => (run (padWord t (original W)))ᴴ * M * (run W.gates)ᴴ)
    (forward W t)
  rw [← Matrix.mul_assoc _ (run _),L,Matrix.one_mul,
    Matrix.mul_assoc _ (ins (embed p W.env t) * run W.gates),
    Matrix.mul_assoc _ (run W.gates),run_unitary,Matrix.mul_one] at E
  rw [run_backward]
  exact E.symm

def diag {d : ℕ} (f : Fin d → Bool) : Operator d :=
  diagonal (fun i => (phase (f i) : ℂ))

theorem clean (g : Steps (p+q+t)) (sign : Bits (p+q) → Bool) (h : law g sign) :
    run g * ins (embed p q t) = ins (embed p q t) * diag (sign ∘ label p q) := by
  ext i j : 1
  rw [OwfCommit.NativeResponseSectors.multiply_insert,diag,Matrix.mul_diagonal,
    ProverResponseLaw.insert]
  simp only [Function.comp_apply,embed_eq,ite_mul,one_mul,zero_mul]
  exact h _ _

def stage (g : Steps (p+W.env+t)) :=
  padWord t (original W) ++ g ++ backward (padWord t (original W))

def rotation (flag : Fin (2^W.env) → Bool) (b : Bool) :=
  (run W.gates)ᴴ * diag (fun j => flag (finProdFinEquiv.symm j).2 == b) * run W.gates

def signal {p q : ℕ} (flag : Fin (2^q) → Bool) (b : Bool) (x : Bits (p+q)) :=
  flag (basis _ (x ∘ Fin.natAdd p)) == b

theorem signal_label (flag : Fin (2^q) → Bool) (b : Bool) :
    signal (p := p) flag b ∘ label p q = (fun j => flag (finProdFinEquiv.symm j).2 == b) := by
  funext i
  obtain ⟨⟨a,c⟩,rfl⟩ := finProdFinEquiv.surjective i
  simp [signal,label,index,Function.comp_def]

def optional (g : Steps (p+W.env+t)) (on : Bool) : Steps (p+W.env+t) :=
  if on then stage W g else []

theorem rotate (g : Steps (p+W.env+t)) (flag : Fin (2^W.env) → Bool) (b on : Bool)
    (h : law g (signal (p := p) flag b)) :
    run (optional W g on) * ins (embed p W.env t) =
      ins (embed p W.env t) * (if on then rotation W flag b else 1) := by
  cases on with
  | false => simp [optional,SimulatorCost.run]
  | true =>
    simp only [optional,ite_true,stage,run_append,rotation]
    rw [Matrix.mul_assoc,Matrix.mul_assoc,forward,← Matrix.mul_assoc (run g),
      clean g _ h,signal_label,← Matrix.mul_assoc,← Matrix.mul_assoc,backward_step]
    simp only [Matrix.mul_assoc]

end
end OwfCommit.SenderMemoryReflect
