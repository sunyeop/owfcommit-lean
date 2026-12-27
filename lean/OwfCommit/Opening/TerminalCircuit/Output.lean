import OwfCommit.Opening.TerminalCircuit.Family
import OwfCommit.Arguments.Implementation.Labels

/-! Pack a uniformly generated, variable-width terminal test in a fixed
polynomial reserve that depends solely on the security parameter. -/
namespace OwfCommit.TerminalCircuitOutput

open ClassicalInteraction
open StackProgramCode (Word)
open StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmPair (pack pair pack_len)
open WordAlgorithmScan (project prefixLen wrap)
open WordAlgorithmPredicate (natLt iteWord)
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine)
open VerifierInputList (Commands)
open HonestImplementationBits (len)
open GateStream (rawStep)
open VerifierInputWalk (Steps)
open RoundSchedulePlan (Plan pad pad_read bytes bytes_length)
open CoherentSimulationShape (Setup physical bits of_bits zeroes)
open ProverInitializationScript (History)
open ProverInitializationTape (Tape)
open GateArithmeticTable (room lift source extended)
open WordAlgorithmSlice (take drop)
open WordAlgorithmTable (Given table)
open WordAlgorithmLoop (Range)
open WordAlgorithmSum (numEq)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2300

open TerminalCircuitLocal (Test)
open TerminalCircuitEmit (Writes)
open TerminalCircuitPad (pad)
open ArgumentImplementationCode (Last)
open ArgumentImplementationJobs (WritesLast gateBytes unary_room)
open ArgumentImplementationReadback (basis_fields)
open ArgumentImplementationView (last)
open ArgumentImplementationPad (matrix extend)
open GateStream (unary)
open CHVBranchTransport (embed)
open ProverInstruments (State)
open SimulatorCost (run)
open Matrix
open TerminalCircuitArm (Coord desc)

theorem clock : Computes id unary (digits id) := by
  apply (prefixLen (unary_room id) (identity _ _)).output
  intro i
  change ones (WordAlgorithmFrame.leading (pack i [])) = _
  rw [WordAlgorithmFrame.leading_pack]
  rfl

variable {X : Type} {n p : X → ℕ} {t : X → Transcript} {c : X → Word}
local notation "V" => gateBytes n t c

def package (T : ∀ i, Test (p i)) (k : ℕ → ℕ) (le : ∀ i, (T i).q ≤ p i + k (n i))
    (i : X) : Last (p i+k (n i)) :=
  let a := TerminalCircuitPad.pad (T i) (le i)
  last (p i+k (n i)) a.prepare a.read a.label a.accept

theorem write (T : ∀ i, Test (p i)) (k : ℕ → ℕ) (le : ∀ i, (T i).q ≤ p i + k (n i))
    (input : Fits n V) (N : Computes n V (digits fun i => p i + k (n i))) (W : Writes n V T) :
    WritesLast n t c (package T k le) := by
  have Z := TerminalCircuitFamily.padded T input N le W
  obtain ⟨F,U,J⟩ := basis_fields input N
  obtain ⟨L,K⟩ := Z.observe Sigma.fst
    (fun i : ArgumentImplementationJobs.Outcome (fun x => p x+k (n x)) => i.2) F U J
  let a := fun i => TerminalCircuitPad.pad (T i) (le i)
  exact ArgumentImplementationLabels.generated (fun i => (a i).prepare) (fun i => (a i).read)
    (fun i => (a i).label) (fun i => (a i).accept) input N Z.prepare Z.read L K

theorem score (T : ∀ i, Test (p i)) (k : ℕ → ℕ) (le : ∀ i, (T i).q ≤ p i + k (n i))
    (i : X) (P : BitProtocol) (v : Transcript) (b : Bool) (ρ : State (2^p i)) :
    OpeningMixture.score ((package T k le i).test v (extend (p i) (k (n i)) ρ)) P (n i) b =
      (T i).score P (n i) v b ρ.density := by
  let U := TerminalCircuitPad.pad (T i) (le i)
  refine (ArgumentImplementationView.score (p i+k (n i)) U.prepare U.read U.label U.accept
    P (n i) v _ b).trans ?_
  refine Eq.trans (b := U.score P (n i) v b ρ.density) ?_
    (TerminalCircuitPad.score (T i) (le i) P (n i) v b ρ.density)
  change U.view.score P _ _ _ (embed (run U.prepare) (embed (matrix (p i) (k (n i))) ρ.density))
    = U.view.score P _ _ _ (embed U.columns ρ.density)
  rw [matrix,TerminalCircuitPack.blank_position]
  change U.view.score P _ _ _ (embed (run U.prepare)
    (embed (ProverResponseLaw.insert (TerminalCircuitPack.blank U.fits)) ρ.density)) = _
  simp only [Test.columns,embed,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem realize (T : ∀ i, Test (p i)) (input : Fits n V)
    (N : Computes n V (digits n)) (P : Computes n V (digits p)) (W : Writes n V T) :
    ∃ (k : ℕ → ℕ), Computes id unary (digits k) ∧
      ∃ z : ∀ i, Last (p i+k (n i)), WritesLast n t c z ∧
        ∀ i (Q : BitProtocol) b (ρ : State (2^p i)),
          OpeningMixture.score ((z i).test (t i) (extend (p i) (k (n i)) ρ)) Q (n i) b =
            (T i).score Q (n i) (t i) b ρ.density := by
  obtain ⟨d,m,H⟩ := size input W.width
  let k := fun j : ℕ => d * (j+1)^m
  have le (i : X) : (T i).q ≤ p i + k (n i) := (H i).trans (Nat.le_add_left ..)
  have L := plus input P (fuel input N d m)
  exact ⟨k,fuel (unary_room id) clock d m,package T k le,write T k le input L W,
    fun i Q b ρ => score T k le i Q (t i) b ρ⟩

end
end OwfCommit.TerminalCircuitOutput
