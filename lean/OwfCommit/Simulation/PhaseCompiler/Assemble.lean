import OwfCommit.Simulation.PhaseCompiler.Stream
import OwfCommit.Machines.StackPrograms.Lower
import OwfCommit.Simulation.PhysicalWorkspace

/-! One finite transducer turns the forward list into the full encoded physical block. -/
namespace OwfCommit.RewindCompilerAssemble

open UniformWordMachine StackProgramCode StackProgramBranches StackProgramUnary
local infixr:62 " ▷ₛ " => StackProgramCode.seq
open StackProgramCopy StackProgramSplit
open GateStream (unary)
open RewindCompilerBank
open RewindCompilerTree RewindCompilerAtoms
open RewindCompilerFrame RewindCompilerBits FiniteGateSet
open RewindCompilerChildren RewindCompilerBody
open RewindCompilerWalk
open RewindCompilerLaunch RewindCompilerSweep
open RewindCompilerFlips
open RewindCompilerStream StackProgramLower
open GateStream (encodeWord rawStep)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def zeroStage : Code :=
  flips false ▷ₛ toggle false ▷ₛ write markZero ▷ₛ toggle true ▷ₛ flips true ▷ₛ out Cell false

def assemble : Code := parse ▷ₛ write header ▷ₛ stream ▷ₛ write matchEnd ▷ₛ zeroStage

def togglesCost (q t : ℕ) := 75*q+33+(2*(t+1)^3*perNode q+1)
def zeroCost (q t : ℕ) :=
  flipCost q t + (togglesCost q t + (12*(5*q+2)+1 +
    (togglesCost q t + (flipCost q t + 1))))

def cost (p t l : ℕ) :=
  let q := p+t+2
  2*p+1+(2*t+1) + (5*(5*q+2)+1 + (2*l+1 + (19*(5*q+2)+1 + zeroCost q t)))

theorem zero_run (p t : ℕ) (h : 0 < t) :
    Runs zeroStage (bank (base p t) [] []) (bank (base p t) [] [])
      (encodeWord ((CanonicalPhaseWords.zeroWord p t).map rawStep)) (zeroCost (p+t+2) t) := by
  have go := (flips_run p t false []).thenDo ((toggle_run p t h false []).thenDo
    ((mark_run p t []).thenDo ((toggle_run p t h true []).thenDo
      ((flips_run p t true []).thenDo (out_run _ false)))))
  rw [zero_bits p t h]
  simp only [List.append_assoc]
  exact go

def extended (p t : ℕ) (h : 0 < t) (u : Word) : Word :=
  unary (p+t+2) ++ u ++ encodeWord ((CanonicalPhaseWords.matchWord p t h).map rawStep) ++
    encodeWord ((CanonicalPhaseWords.zeroWord p t).map rawStep)

theorem init_bank (u : Word) : init Cell.input u = bank (base 0 0) u [] := by
  funext s
  cases s with
  | reg r => cases r <;> rfl
  | _ => rfl

theorem assembled (p t : ℕ) (h : 0 < t) (u : Word) :
    Runs assemble (init .input (inputWord p t u)) (bank (base p t) [] [])
      (extended p t h u) (cost p t u.length) := by
  rw [init_bank,extended,matching]
  have go := (parse_run p t u).thenDo ((header_run p t u).thenDo
    ((stream_run p t u).thenDo ((match_run p t []).thenDo (zero_run p t h))))
  simp only [List.append_assoc,List.nil_append] at go ⊢
  exact go

def allowance (n : ℕ) := 5000*(n+1)^4

theorem time_le (p t : ℕ) (u : Word) : cost p t u.length ≤ allowance (inputWord p t u).length := by
  simp only [inputWord,List.length_append,unary,List.length_replicate,List.length_cons,List.length_nil]
  unfold cost allowance zeroCost flipCost togglesCost perNode
  dsimp only
  ring_nf
  omega

variable {d : ℕ}

def source (W : PhysicalWorkspace.Program d) : Word :=
  inputWord (Nat.clog 2 d) W.bits (encodeWord (W.forward.map rawStep))

theorem emits (W : PhysicalWorkspace.Program d) :
    Runs assemble (init .input (source W)) (bank (base (Nat.clog 2 d) W.bits) [] [])
      (GateStream.encode W.block) (allowance (source W).length) :=
  (assembled (Nat.clog 2 d) W.bits W.positive (encodeWord (W.forward.map rawStep))).weaken (time_le ..)

theorem uniform : ∃ P : UniformWordMachine.Program, ∀ {d : ℕ} (W : PhysicalWorkspace.Program d),
    ∃ a, P.run (allowance (source W).length+1) (source W) = some a ∧
      a.output = GateStream.encode W.block := by
  obtain ⟨P,hP⟩ := StackProgramLower.compile assemble .input
  exact ⟨P,fun W => hP (emits W)⟩

end OwfCommit.RewindCompilerAssemble
