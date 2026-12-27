import OwfCommit.Strings.External.ReflectGate
import OwfCommit.Strings.External.ReflectMachine

/-!
# Placing the acceptance flag and returning the workspace to zero

The reversible evaluator places its one output immediately before
its final scratch wire. The width and gate list do not depend on any
basis input to the quantum register.
-/
namespace OwfCommit.LengthReflect

open ClassicalInteraction Matrix SimulatorCost
open StringCommitment (Sender Row)
open TerminalCircuitArm (Coord desc)
open TerminalCircuitMarker (scratch compute state Ready)
open TerminalCircuitLocal (test load)
open TerminalCircuitPack (blank_position)
open CoherentSimulationShape (zeroes)
open ArgumentImplementationPad (matrix)
open FiniteGateSet (basis)
open UniformWordMachine (Machine)
open VerifierInputWalk (Steps)
open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

variable {m : ℕ → ℕ} (A : Sender m) (M : Machine) (n : ℕ) (x : Row)

def extra :=
  (header n x).length + scratch M (A.width n + (header n x).length) + 1 + 1

def physical := test (marker A n x) M (header n x)

local notation "T" => physical A M n x
local notation "K" => extra A M n x
local notation "B" => marker A n x
local notation "H" => header n x
local notation "J" => matrix (A.width n) K

def wire : Fin (A.width n + K) := ⟨A.width n + K - 2,by
  unfold extra
  omega⟩

def readWord : Steps (A.width n + K) := (T).read
def evaluator : Steps (A.width n + K) := (T).prepare

def steps : Steps (A.width n + K) :=
  program (readWord A M n x) (evaluator A M n x) (wire A M n x)

theorem read_eq : run (readWord A M n x) * J = J * run (A.read n x.1 x.2) := by
  rw [matrix,blank_position]
  exact TerminalCircuitPack.run_lift (Nat.le_add_right _ K) (A.read n x.1 x.2) _ _

theorem prepare_eq : evaluator A M n x = load B M H ++ compute B M H := by
  change ([] : Steps (TerminalCircuitMarker.size B M H)) ++ load B M H ++ compute B M H ++ [] = _
  rw [List.nil_append,List.append_nil]

theorem initialized :
    run (evaluator A M n x) * J =
      run (compute B M H) * ProverResponseLaw.insert (state B M H (fun _ => false)) := by
  rw [prepare_eq,run_append,Matrix.mul_assoc,matrix,blank_position]
  exact congrArg
    (fun Z : Matrix (Coord (TerminalCircuitMarker.size B M H)) (Coord (B).q) ℂ =>
      run (compute B M H) * Z) (TerminalCircuitLocal.load_eq B M H)

theorem flag_bit (i : Coord (A.width n)) :
    (basis (A.width n + K)).symm (state B M H ((B).mark i) i) (wire A M n x) =
      A.accept n x.1 x.2 i := by
  let prefixBits := desc i ++ H ++ zeroes (scratch M (A.width n + (H).length))
  let j : Coord (A.width n + K) := state B M H ((B).mark i) i
  let b := wire A M n x
  have bits : desc j = prefixBits ++ [A.accept n x.1 x.2 i,false] := by
    unfold j
    rw [TerminalCircuitMarker.desc_state]
    simp [prefixBits,TerminalCircuitMarker.suffix,TerminalCircuitMarker.width,marker,zeroes,
      List.ofFn_succ,List.append_assoc]
  have idx : prefixBits.length = b.val := by
    change prefixBits.length = A.width n + K - 2
    simp only [prefixBits,extra,List.length_append,TerminalCircuitArm.desc_length,
      CoherentSimulationShape.zeroes_len]
    omega
  have sel : (desc j)[b.val]? = some ((basis (A.width n + K)).symm j b) := by
    rw [desc,List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using b.isLt),
      List.getElem_ofFn]
  rw [bits,List.getElem?_append_right idx.le,idx,Nat.sub_self] at sel
  exact (Option.some.inj sel).symm

theorem carries (ok : Ready B M H) :
    FiniteFlagPhase.Carries (run (evaluator A M n x) * J)
      (fun j => (basis (A.width n + K)).symm j (wire A M n x)) (A.accept n x.1 x.2) := by
  intro j i pos
  rw [initialized,OwfCommit.NativeResponseSectors.multiply_insert,
    TerminalCircuitMarker.apply_bit B M H ok] at pos
  by_cases h : j = state B M H ((B).mark i) i
  · subst j
    exact flag_bit A M n x i
  · exact (pos (ite_eq_right h)).elim

theorem clean (ok : Ready B M H) :
    run (steps A M n x) * J = J * reflection A n x :=
  clean_program (A.read n x.1 x.2) (readWord A M n x) (evaluator A M n x) (wire A M n x) J
    (A.accept n x.1 x.2) (read_eq A M n x) (carries A M n x ok)

end
end OwfCommit.LengthReflect
