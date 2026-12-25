import V19EmitProofPhysical
import V19EmitProofNative
import V19EmitProofSlots
import V19EmitProofJudge
import V19PivotProofBanksAction

/-! A one-step row plan on precisely the sender's private memory.
Its word depends only on the public fields. The cost and the bound
on the next coordinate do not depend on a valid prior trajectory. -/
namespace OwfCommit.V19EmitProofPlan

open ClassicalInteraction
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19UniformSender (Program)
open V19CampaignProofNode (Row carry action)
open V19ResponderProofLink (Live)
open V19FlowProofPlan (Plan Bounded)
open V19ScheduleProofPlan (pad)
open V19PivotProofBanksAction (nodes)
open V19PivotProofView (Fields)
open V19EmitProofOutcome (Point)
open V19EmitProofCoin (Coin)
open V19EmitProofBudget (probes width)
open V19EmitProofFrames (total)
open V19EmitProofCalls (capacity enough)
open V19EmitProofReform (env)
open V19EmitProofPost (regular switching)
open V19EmitProofPhysical (normal switch)
open V19EmitProofSlots (decode)
open V19EmitProofJudge (judge)
open V19TailProofCode (point)
open scoped Classical
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option maxRecDepth 2500
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (P : BitProtocol) (A : Program)
    (z : Fields) (c : Coin) (b : ℕ) (use : Bool) (y : Bits (z.w+1)) (k : ℕ)

local notation "M" => V19UniformSender.interpreter.circuit P A z.n
local notation "H" => (V19Abort.rule I.wire f).valid z.n
local notation "S" => V19PivotProof.prep hf C W P A z
local notation "N" => probes c b
local notation "K" => width c b
local notation "B" => capacity S c N K
local notation "J" => V19PivotProof.size hf C W P A z
local notation "V" => env J (total z.w c.bits N K) B
local notation "D" => decode P A H z (m := J)

def space := V

def word : V19SharedOpening.Word (M).memory (M).memory :=
  if use then switch S c b B else normal S c b B y

def post := judge S c N K B D use y

def plan : Plan (Option (Row Point z.w)) (M).memory k :=
  if use then
    V19FlowProofLocal.action k (switch S c b B) (switching S c N K B D)
  else
    V19ResponderProofLocal.map
      (V19FlowProofLocal.action k (normal S c b B y) (regular S c N K B D))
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
  · exact (V19EmitProofJudge.normal S c N K B D y _).symm
  · exact (V19EmitProofJudge.switched S c N K B D y _).symm

theorem growth (h : List (Bits k)) (x : Row Point z.w)
    (eq : (plan hf C W P A z c b use y k).output h = some x) :
    (point x.2.2.1).length ≤ (point (z.t,z.ctrl)).length +
      (4*(z.pos+1+z.w) + 16 + (V19UniformSender.observer A).fuel z.n) := by
  rw [output_eq] at eq
  exact V19EmitProofJudge.transfer S c N K B D y _ use
    (fun q => (point q).length ≤ (point (z.t,z.ctrl)).length +
      (4*(z.pos+1+z.w) + 16 + (V19UniformSender.observer A).fuel z.n))
    (V19EmitProofSlots.growth P A H z) x eq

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
  have law := V19EmitProofSlots.correct P A H z (V19PivotProof.machine hf C W P A)
  cases use with
  | true =>
    exact (V19EmitProofPhysical.run_switch S c b B (enough S c N K) D law hb k small G g).symm
  | false =>
    rw [plan,ite_eq_right (by decide : ¬ false = true),V19ResponderProofLocal.eval_map]
    exact (V19EmitProofPhysical.run_normal S c b B (enough S c N K) D law y k small
      (G ∘ Option.map (carry y)) g).symm

end
end OwfCommit.V19EmitProofPlan
