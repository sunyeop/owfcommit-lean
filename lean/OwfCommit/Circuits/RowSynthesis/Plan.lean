import OwfCommit.Circuits.RowSynthesis.Physical
import OwfCommit.Circuits.RowSynthesis.Native
import OwfCommit.Circuits.RowSynthesis.Slots
import OwfCommit.Circuits.RowSynthesis.Judge
import OwfCommit.Extraction.PivotCircuit.BanksAction

/-! A one-step row plan on precisely the sender's private memory.
Its word depends only on the public fields. The cost and the bound
on the next coordinate do not depend on a valid prior trajectory. -/
namespace OwfCommit.RowSynthesisPlan

open ClassicalInteraction
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open SenderMachine (Program)
open RecorderConstructionNode (Row carry action)
open ResponseSamplerLink (Live)
open MeasuredProgramPlan (Plan Bounded)
open RoundSchedulePlan (pad)
open PivotCircuitBanksAction (nodes)
open PivotCircuitView (Fields)
open RowSynthesisOutcome (Point)
open RowSynthesisCoin (Coin)
open RowSynthesisBudget (probes width)
open RowSynthesisFrames (total)
open RowSynthesisCalls (capacity enough)
open RowSynthesisReform (env)
open RowSynthesisPost (regular switching)
open RowSynthesisPhysical (normal switch)
open RowSynthesisSlots (decode)
open RowSynthesisJudge (judge)
open HonestSuffixCode (point)
open scoped Classical
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option maxRecDepth 2500
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (P : BitProtocol) (A : Program)
    (z : Fields) (c : Coin) (b : ℕ) (use : Bool) (y : Bits (z.w+1)) (k : ℕ)

local notation "M" => SenderMachine.interpreter.circuit P A z.n
local notation "H" => (ExchangeGrammar.rule I.wire f).valid z.n
local notation "S" => PivotCircuit.prep hf C W P A z
local notation "N" => probes c b
local notation "K" => width c b
local notation "B" => capacity S c N K
local notation "J" => PivotCircuit.size hf C W P A z
local notation "V" => env J (total z.w c.bits N K) B
local notation "D" => decode P A H z (m := J)

def space := V

def word : SharedOpening.Word (M).memory (M).memory :=
  if use then switch S c b B else normal S c b B y

def post := judge S c N K B D use y

def plan : Plan (Option (Row Point z.w)) (M).memory k :=
  if use then
    MeasuredProgramLocal.action k (switch S c b B) (switching S c N K B D)
  else
    ResponseSamplerLocal.map
      (MeasuredProgramLocal.action k (normal S c b B y) (regular S c N K B D))
      (Option.map (carry y))

def bill := space hf C W P A z c b + (word hf C W P A z c b use y).gates.length

theorem space_le : space hf C W P A z c b ≤ bill hf C W P A z c b use y :=
  Nat.le_add_right _ _

theorem word_eq (h : List (Bits k)) :
    (plan hf C W P A z c b use y k).word h = some (word hf C W P A z c b use y) := by
  cases use <;> rfl

theorem output_eq (h : List (Bits k)) :
    (plan hf C W P A z c b use y k).output h =
      post hf C W P A z c b use y (pad (space hf C W P A z c b) (h.headD (fun _ => false))) := by
  cases use
  · exact (RowSynthesisJudge.normal S c N K B D y _).symm
  · exact (RowSynthesisJudge.switched S c N K B D y _).symm

theorem growth (h : List (Bits k)) (x : Row Point z.w)
    (eq : (plan hf C W P A z c b use y k).output h = some x) :
    (point x.2.2.1).length ≤ (point (z.t,z.ctrl)).length +
      (4*(z.pos+1+z.w) + 16 + (SenderMachine.observer A).fuel z.n) := by
  rw [output_eq] at eq
  exact RowSynthesisJudge.transfer S c N K B D y _ use
    (fun q => (point q).length ≤ (point (z.t,z.ctrl)).length +
      (4*(z.pos+1+z.w) + 16 + (SenderMachine.observer A).fuel z.n))
    (RowSynthesisSlots.growth P A H z) x eq

theorem bounded (small : bill hf C W P A z c b use y ≤ k) :
    Bounded (plan hf C W P A z c b use y k) 1 := by
  intro h _ U eq
  rw [word_eq] at eq
  obtain rfl := Option.some.inj eq
  refine ⟨?_,?_,(Nat.le_add_left _ _).trans small⟩
  · cases use <;> intro i <;> rfl
  · have hV : space hf C W P A z c b ≤ k := (Nat.le_add_right _ _).trans small
    cases use <;> exact hV

theorem live (hb : 0 < b) (small : space hf C W P A z c b ≤ k) :
    Live Eq Eq id (plan hf C W P A z c b use y k) 1
      (action (nodes M H z.offset c b hb) z.pos z.w (z.t,z.ctrl) use y) := by
  intro E G e g same
  have eq : E = G := by
    funext o
    cases o with
    | none => exact e.trans g.symm
    | some a => exact same a
  subst E
  have law := RowSynthesisSlots.correct P A H z (PivotCircuit.machine hf C W P A)
  cases use with
  | true =>
    exact (RowSynthesisPhysical.run_switch S c b B (enough S c N K) D law hb k small G g).symm
  | false =>
    rw [plan,ite_eq_right (by decide : ¬ false = true),ResponseSamplerLocal.eval_map]
    exact (RowSynthesisPhysical.run_normal S c b B (enough S c N K) D law y k small
      (G ∘ Option.map (carry y)) g).symm

end
end OwfCommit.RowSynthesisPlan
