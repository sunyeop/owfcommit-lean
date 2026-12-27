import OwfCommit.Opening.OpeningNativeControl
import OwfCommit.Opening.OpeningNativeExchange
import OwfCommit.Opening.OpeningSourceResponse

/-! Apply the finite controlled-word compiler to the physical answer word
of the reached opening reduction. -/
namespace OwfCommit.OpeningNativeSourceCall

open ArgumentReduction ClassicalInteraction GraphInteraction HamiltonianProtocol Matrix
open ProverInstruments ProverResponseLaw SimulatorCost FiniteGateSet SharedOpeningProgram
open NPReachableRows NPLocalResponse

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

open private OwfCommit.NPLocalResponse.insert_comp from OwfCommit.Arguments.Provers.LocalResponse
open private OwfCommit.NativeResponseSectors.insert_gram from OwfCommit.Extraction.NativeResponseSectors

private def resized {a q : ℕ} (same : a = 2^q) (code : List (Step gates a)) :
    List (Step gates (2^q)) := same ▸ code

private def sector {a q : ℕ} (same : a = 2^q) (enabled : Bool) : Fin a ↪ Fin (2^(q+2)) :=
  (finCongr same).toEmbedding.trans (OpeningNativeControl.encoding enabled)

private theorem resized_length {a q : ℕ} (same : a = 2^q) (code : List (Step gates a)) :
    (resized same code).length = code.length := by subst a; rfl

noncomputable section

private theorem resized_initialized {a q : ℕ} (same : a = 2^q) (code : List (Step gates a))
    (enabled : Bool) :
    run (OpeningNativeControl.word (resized same code)) * ProverResponseLaw.insert (sector same enabled) =
      ProverResponseLaw.insert (sector same enabled) * (if enabled then run code else 1) := by
  subst a
  exact OpeningNativeControl.initialized code enabled

end

open SharedOpening (Word)

variable {d p : ℕ} (W : Word d (2^p))

private theorem sizeEq : 2^p*2^W.env = 2^(p+W.env) := (pow_add 2 p W.env).symm

/-- Keep the measured word's original memory and environment coordinates
inside the nominated clean-scratch control sector. -/
def live (enabled : Bool) : Fin (2^p*2^W.env) ↪ Fin (2^(p+W.env+2)) :=
  sector (sizeEq W) enabled

def word : OpeningControlledGate.Word (p+W.env+2) :=
  OpeningNativeControl.word (resized (sizeEq W) W.gates)

theorem word_length : (word W).length ≤ 64*W.gates.length := by
  simpa [word,resized_length] using OpeningNativeControl.word_length (resized (sizeEq W) W.gates)

def raw : List RawStep := OpeningNativeControl.raw (resized (sizeEq W) W.gates)

@[simp] theorem decode_raw : (raw W).mapM (decodeStep (p+W.env+2)) = some (word W) :=
  OpeningNativeControl.decode_raw _

noncomputable section

/-- The active sector computes the same coherent columns as the measured
answer word. The inactive sector preserves its original initialized bases. -/
theorem word_on_blank (enabled : Bool) :
    run (word W) * ProverResponseLaw.insert (W.blank.trans (live W enabled)) =
      if enabled then ProverResponseLaw.insert (live W enabled) * W.columns
      else ProverResponseLaw.insert (W.blank.trans (live W enabled)) := by
  rw [← OwfCommit.NPLocalResponse.insert_comp,← Matrix.mul_assoc]
  have actual := resized_initialized (sizeEq W) W.gates enabled
  change run (word W) * ProverResponseLaw.insert (live W enabled) =
    ProverResponseLaw.insert (live W enabled) * (if enabled then run W.gates else 1) at actual
  rw [actual,Matrix.mul_assoc]
  cases enabled
  · simp
  · rfl

/-- When the control pattern exchanges the two initialized placements,
the conjugated physical word is the reflection for the measured answer's
coherent columns. The routing layout certifies the two coordinate sets. -/
theorem reflection_on_blank (controls : List (Fin (p+W.env+2))) (pattern : Bits (p+W.env+2))
    (target spare : Fin (p+W.env+2)) (distinct : (target::spare::controls).Nodup)
    (routing : OpeningNativeExchange.Layout (d := d) controls pattern target)
    (input : routing.input = W.blank.trans (live W false))
    (output : routing.blank = W.blank.trans (live W true)) :
    run (OpeningNativeExchange.reflection controls pattern target spare distinct (word W)) =
      ResponseReflection.matrix (ProverResponseLaw.insert (W.blank.trans (live W false)))
        (ProverResponseLaw.insert (live W true) * W.columns) := by
  rw [OpeningNativeExchange.reflection_exact controls pattern target spare distinct routing,input,output,
    word_on_blank W false,word_on_blank W true]
  simp

variable {R : Relation} (A : Program R) (n p : ℕ)

local notation "answer[" h "," b "]" => adaptivePhysical A.toHardware n (2^p) (Query.answer n h b)

/-- Gate generation uses the same adaptive query, including its empty
fallback when the prover's machine fails to supply a valid word. -/
theorem adaptive_size (h : Row Message) (b : Bool) :
    (word (answer[h,b]).1).length ≤ 64*A.gates.fuel n := by
  apply (word_length (answer[h,b]).1).trans
  have count := adaptivePhysical_size A.toHardware n (2^p) (Query.answer n h b)
  exact Nat.mul_le_mul_left 64 (by omega)

variable (P : BitProtocol) (x : Message) (G : GraphInstance) (j : ℕ)
  (t : Commitments G.vertices) (c : Message) (ρ : State (2^p))

local notation "U" => (NPGenerator.install (uniformFamily R) uniformGenerators)
local notation "history" => (Prepared.live x G j t ⟨2^p,c,ρ⟩ : Prepared ((U).machines.Memory A n) P n)
local notation "physical[" b "]" => (answer[⟨x,G,j,t,c,2^p⟩,b]).1

/-- Relabel the active physical basis rows into the original response
workspace. This compares the controlled physical circuit to the exact
response columns of the same reached history, including refusals. -/
theorem adaptive_response_columns (b : Bool) :
    let w := physical[b]
    let label := ProverResponseLaw.insert (OpeningSourceResponse.placedCoord A P n x G j t c ρ b) *
      (ProverResponseLaw.insert (live w true))ᴴ
    label * (run (word w) * ProverResponseLaw.insert (w.blank.trans (live w true))) = responseColumns history b := by
  dsimp only
  rw [word_on_blank]
  simp only [ite_true]
  rw [← Matrix.mul_assoc,Matrix.mul_assoc (ProverResponseLaw.insert _),
    OwfCommit.NativeResponseSectors.insert_gram,Matrix.mul_one]
  rw [OpeningSourceResponse.placedCoord,← OwfCommit.NPLocalResponse.insert_comp,
    Matrix.mul_assoc,OpeningSourceResponse.measured_embed]
  rfl

end
end OwfCommit.OpeningNativeSourceCall
