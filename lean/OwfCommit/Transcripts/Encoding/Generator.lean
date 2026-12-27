import OwfCommit.Transcripts.Encoding.Cost

/-!
# Generating the buffer width and NAND circuit from the public input size

For each fixed pair of polynomial coefficients, the generator takes unary
source size. No witness, event contents or auxiliary quantum state is used.
-/
namespace OwfCommit.TranscriptBuffer
open StackProgramUnary (ones)
open StackProgramCompose (Outputs)
open UniformWordMachine (Machine)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits number plus size)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmPair (pack)
open WordAlgorithmMul (times)
set_option maxHeartbeats 390000
set_option backward.isDefEq.respectTransparency false

def width (c k s : ℕ) := c*(s+1)^k

namespace Processor
variable (H : Processor) (c k : ℕ)

def Generates (M : Machine) : Prop :=
  ∀ s, Outputs M s (ones s) (pack (width c k s) (H.layout (arity (width c k s))).encode)

theorem generate : ∃ M, H.Generates c k M := by
  let b := width c k
  let n := fun s => arity (b s)
  have F : Fits (id : ℕ → ℕ) (digits id) := WordAlgorithmJoin.fit.mpr (self _)
  have W : Computes id (digits id) (digits b) := WordAlgorithmMul.fuel F (identity _ _) c k
  have N : Computes id (digits id) (digits n) := plus F (times F (number F 6) W) (number F 12)
  have emitted : Computes id (digits id) (fun t => (H.layout t).encode) :=
    WordAlgorithmInvoke.computes H.generator F (self _) H.emits
  have code := N.seq ((emitted.restrict n).raise (size F N))
  have g := WordAlgorithmPair.mk F W code
  exact WordAlgorithmRelease.machine g (fits_of_computes g F)

theorem cost (M : Machine) : Poly id (fun s => M.fuel s + H.budget (width c k s)) :=
  ((self id).fuel M).add (H.budget_poly.compose
    (show Poly id (width c k) from ⟨c,k,fun _ => le_rfl⟩))

end Processor
end OwfCommit.TranscriptBuffer
