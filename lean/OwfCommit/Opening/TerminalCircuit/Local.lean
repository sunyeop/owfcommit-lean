import OwfCommit.Opening.TerminalCircuit.Marker
import OwfCommit.Simulation.Randomness.Init

/-! A typed local experiment. One word prepares the state prior to the
external opening check. A second word rotates each retained sector and
a Boolean predicate reads the result. -/
namespace OwfCommit.TerminalCircuitLocal

open ClassicalInteraction Matrix ProverResponseLaw SimulatorCost FiniteGateSet
open TerminalCircuitArm (Arm Coord desc desc_inj desc_length)
open TerminalCircuitView (View)
open StackProgramCode (Word)
open VerifierInputWalk (Steps)
open CoherentSimulationShape (bits of_bits zeroes zeroes_add)
open UniformWordMachine (Machine)
open TerminalCircuitPack (slot desc_slot blank desc_blank read_slot drop_slot run_lift)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2200

open private OwfCommit.NPLocalResponse.insert_comp from OwfCommit.Arguments.Provers.LocalResponse

structure Test (p : ℕ) where
  q : ℕ
  fits : p ≤ q
  prepare : Steps q
  read : Steps q
  label : Coord q → Word
  accept : Coord q → Bool

variable {p : ℕ}

namespace Test

variable (T : Test p)

def view : View (2^T.q) := ⟨run T.read,T.label,T.accept⟩

def columns := run T.prepare * insert (blank T.fits)

def score (P : BitProtocol) (n : ℕ) (t : Transcript) (b : Bool) (σ : Operator (2^p)) :=
  T.view.score P n t b (CHVBranchTransport.embed T.columns σ)

end Test

open TerminalCircuitMarker
variable (a : Arm p) (M : Machine) (header : Word)

local notation "N" => size a M header
local notation "R" => a.q + a.spare
local notation "off" => (fun _ : Fin a.flags => false)
local notation "rest" => scratch M (width a header) + a.flags + 1

theorem room : R ≤ N := Nat.le_add_right _ _

theorem space : a.q ≤ N := (Nat.le_add_right _ _).trans (room a M header)

def load : Steps N := SimulatorCoinsInit.init N R header 0

theorem load_eq :
    run (load a M header) * insert (blank (space a M header)) = insert (state a M header off) := by
  let pre := fun i : Coord a.q => desc i ++ zeroes a.spare
  have e : N - a.q = a.spare + (header.length + rest) := by unfold TerminalCircuitMarker.size; omega
  have start := SimulatorCoinsInit.start_eq (header := header) (c := 0) (b := R)
    (blank (space a M header)) (fun _ => state a M header off) pre (zeroes rest)
    (fun i => by simp [pre])
    (fun i => by
      change desc _ = _
      rw [desc_blank,e,zeroes_add,zeroes_add]
      simp only [pre,Nat.add_zero,List.append_assoc,zeroes])
    (fun x i => by
      change desc _ = _
      rw [desc_state]
      have h : List.ofFn off = zeroes a.flags := List.ofFn_const _ _
      simp only [pre,suffix,h,zeroes_add,List.ofFn_zero,List.append_nil,List.append_assoc]
      rfl)
  simpa only [load,Fintype.sum_unique,pow_zero,one_smul] using start

def prepare : Steps N :=
  TerminalCircuitPack.lift (space a M header) a.full ++ load a M header ++ compute a M header ++
    TerminalCircuitPack.lift (room a M header) a.turn

def flagsOf (j : Coord N) : Bits a.flags :=
  bits a.flags ((((desc j).drop R).drop (header.length + scratch M (width a header))).take a.flags)

def test : Test p where
  q := N
  fits := (TerminalCircuitPack.fits a).trans (space a M header)
  prepare := prepare a M header
  read := TerminalCircuitPack.lift (room a M header) a.read
  label j := a.label (TerminalCircuitPack.read R j)
  accept j := a.accept (flagsOf a M header j) (TerminalCircuitPack.read R j)


theorem columns (ok : Ready a M header) :
    (test a M header).columns = ∑ y, insert (embed a M header y) * a.columns y := by
  have b : blank ((TerminalCircuitPack.fits a).trans (space a M header)) = a.input.trans (blank (space a M header)) := by
    rw [TerminalCircuitPack.input_eq,TerminalCircuitPack.blank_trans]
  change run (prepare a M header) * insert (blank ((TerminalCircuitPack.fits a).trans (space a M header))) = _
  rw [b,← OwfCommit.NPLocalResponse.insert_comp,prepare,run_append,run_append,run_append]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ _ (insert a.input),show
    run (TerminalCircuitPack.lift (space a M header) a.full) * insert (blank (space a M header)) =
      insert (blank (space a M header)) * run a.full from run_lift _ _ _ _]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (run (load a M header)),load_eq,
    ← Matrix.mul_assoc (run (compute a M header)),TerminalCircuitMarker.columns a M header ok,
    Matrix.sum_mul,Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
    show run (TerminalCircuitPack.lift (room a M header) a.turn) * insert (embed a M header y) =
      insert (embed a M header y) * run a.turn from run_lift _ _ _ _]
  simp only [Arm.columns,Arm.raw,Matrix.mul_assoc]

theorem flagsOf_embed (y : Bits a.flags) (i : Coord R) :
    flagsOf a M header (embed a M header y i) = y := by
  have tail : (suffix a M header y).drop (header.length + scratch M (width a header)) =
      List.ofFn y ++ [false] := by
    let h := header ++ zeroes (scratch M (width a header))
    have eq : h.length = header.length + scratch M (width a header) := by simp [h]
    rw [← eq,suffix,List.append_assoc]
    exact List.drop_left
  have tag : (List.ofFn y ++ [false]).take a.flags = List.ofFn y := by
    simpa only [List.length_ofFn] using (show (List.ofFn y ++ [false]).take (List.ofFn y).length =
      List.ofFn y from List.take_left)
  rw [flagsOf,embed,drop_slot,tail,tag]
  exact List.ofFn_injective (of_bits List.length_ofFn)

theorem embeds (y : Bits a.flags) :
    View.Embeds (test a M header).view (a.view y) (embed a M header y) (embed a M header y) := by
  refine ⟨run_lift _ _ _ _,?_,?_⟩
  · intro i
    change a.label (TerminalCircuitPack.read R (embed a M header y i)) = a.label i
    rw [embed,read_slot]
  · intro i
    change a.accept (flagsOf a M header (embed a M header y i)) (TerminalCircuitPack.read R
      (embed a M header y i)) = a.accept y i
    rw [flagsOf_embed,embed,read_slot]

theorem score (ok : Ready a M header) (P : BitProtocol) (n : ℕ) (t : Transcript) (b : Bool)
    (σ : Operator (2^p)) : (test a M header).score P n t b σ = a.score P n t b σ := by
  rw [Test.score,columns a M header ok]
  exact View.sum _ a.view (embed a M header) (embed a M header) (embeds a M header)
    (embed_sep a M header) a.columns _ _ _ _ _

end
end OwfCommit.TerminalCircuitLocal
