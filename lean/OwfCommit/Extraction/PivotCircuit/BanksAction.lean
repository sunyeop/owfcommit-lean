import OwfCommit.Extraction.PivotCircuit.BanksProbe
import OwfCommit.Extraction.PivotCircuit.BanksLift
import OwfCommit.Recording.Construction.Node
import OwfCommit.Recording.Controller.Setup

/-! The successful branches of either finite node preserve equality on
idle registers as well as the source recorder's reachable subspace. -/
namespace OwfCommit.PivotCircuitBanksAction

open Matrix ClassicalInteraction ProverInstruments HeavyParentInstrument NativeSenderOpening
open PivotCircuitBanksMatrix PivotCircuitBanksGate
open CHVFullSpaceNode (finishRow)
open CHVWireOracle (Coordinate)
open RowSynthesisRead (success reply switched report)
open RowSynthesisNode (rewind switch)
open RowSynthesisCoin (Coin)
open RecorderConstructionNode (Row carry Nodes action)
open ResponseSamplerEmbed (route pull_route)
open ResponseSamplerLink (Relation Live)
open EffectBound (pull)
open HeavyWorkspaceSender (Layout retainedLayout retainedCount retainedCircuit)
open HeavyHistoryWorkspace (onData)
open RepairOperation
open RetainedWorkspace (dim)
open MeasuredProgramPlan (Plan eval)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2500
set_option maxHeartbeats 1200000

variable {s d D w : ℕ} {Q : Type} {P : Bits w → Program (Option (Bool × Q)) d}
    {T : Bits w → Program (Option (Bool × Q)) D} {e : Fin d × Fin s ≃ Fin D}

structure Preserves (e : Fin d × Fin s ≃ Fin D) (R : Relation D d) : Prop where
  zero : R 0 0
  step : ∀ {A B X Y}, Copies e e A B → R Y X → R (Bᴴ * Y * B) (Aᴴ * X * A)
  sum : ∀ {L : Type} [Fintype L] {X : L → Operator d} {Y : L → Operator D},
    (∀ i, R (Y i) (X i)) → R (∑ i, Y i) (∑ i, X i)

def row (P : Bits w → Program (Option (Bool × Q)) d) (c : Coin) (r : ℕ) (hr : 0 < r)
    (b : Bool) (y : Bits (w+1)) : Program (Option (Row Q w)) d :=
  if b then finishRow P (switch P c r hr)
  else route (finishRow P (rewind P c r y)) (Option.map (carry y))

theorem compare (U : Rows P T e) {R : Relation D d} (g : Preserves e R)
    (c : Coin) (r : ℕ) (hr : 0 < r) (b : Bool) (y : Bits (w+1))
    (A : Option (Row Q w) → Operator D) (B : Option (Row Q w) → Operator d)
    (ha : A none = 0) (hb : B none = 0) (h : ∀ i, R (A i) (B i)) :
    R (pull (row T c r hr b y) A) (pull (row P c r hr b y) B) := by
  cases b with
  | false =>
    rw [row,row,ite_eq_right (by decide : ¬ false = true),ite_eq_right (by decide : ¬ false = true),
      pull_route,pull_route,
      RowSynthesisRead.normal T c r y _ ha,RowSynthesisRead.normal P c r y _ hb,
      ← (U.tag c).sum_comp]
    apply g.sum
    intro a
    rw [U.response_tag]
    exact g.step (U.response c r y a) (h _)
  | true =>
    rw [row,row,ite_eq_left rfl,ite_eq_left rfl,
      RowSynthesisRead.switching T c r hr A ha,RowSynthesisRead.switching P c r hr B hb,
      ← (U.recordTag c).sum_comp]
    apply g.sum
    intro a
    rw [U.switched_tag]
    exact g.step (U.switched_copies c r a) (h _)

def nodes (C : Circuit) (live : Transcript → Bool) (offset : ℕ)
    (c : Coin) (r : ℕ) (hr : 0 < r) : Nodes (Coordinate C) C.memory :=
  fun pos w q =>
    let P := CHVCoherentRow.rowProgram C live offset pos w q
    ⟨fun y => finishRow P (rewind P c r y),finishRow P (switch P c r hr)⟩

variable {X : Type} [Fintype X] {m : ℕ} (J : Instrument X m) (slots ref used : ℕ)
local notation "L" => retainedLayout J slots ref
local notation "lift" => onData J slots ref

theorem full : Preserves (L).coordinates.symm (fun A B => A = lift B) := by
  constructor
  · exact (map_zero _).symm
  · intro A B U V h k
    subst V
    exact eq_extend L L ((h.adj.mul (extend L L U)).mul h)
  · intro α _ U V h
    simp only [h,map_sum]

theorem restricted : Preserves (L).coordinates.symm (Restricts J slots ref used) := by
  constructor
  · exact restrict_zero
  · intro A B U V h k
    rw [eq_extend L L h]
    exact k.data A
  · intro α _ U V h
    exact restrict_sum h

variable {Z : Type} [Fintype Z] (C : Circuit) (K : Instrument Z C.memory)
  (W p : ℕ) (a : Fin p) (live : Transcript → Bool) (offset pos w : ℕ) (q : Coordinate C)
  (c : Coin) (r : ℕ) (hr : 0 < r) (b : Bool) (y : Bits (w+1))

local notation "U₁" => retainedCircuit C K W p a
local notation "bare" => action (nodes C live offset c r hr) pos w q b y
local notation "wide" => action (nodes U₁ live offset c r hr) pos w q b y
local notation "φ" => onData K W p

theorem pull_full (E : Option (Row (Coordinate C) w) → Operator C.memory) (hz : E none = 0) :
    pull wide (fun x => φ (E x)) = φ (pull bare E) := by
  exact compare (PivotCircuitBanksLift.lift C (retainedLayout K W p)
    (Layout.product C.output (retainedCount K W p))
    (HeavyWorkspaceSender.retainedBlank K W p a) live offset pos w q)
    (full K W p) c r hr b y _ E ((congrArg φ hz).trans (map_zero _)) hz (fun _ => rfl)

theorem pull_restricted (A : Option (Row (Coordinate C) w) → Operator (dim K W p))
    (B : Option (Row (Coordinate C) w) → Operator C.memory)
    (ha : A none = 0) (hb : B none = 0) (h : ∀ i, Restricts K W p used (A i) (B i)) :
    Restricts K W p used (pull wide A) (pull bare B) :=
  compare (PivotCircuitBanksLift.lift C (retainedLayout K W p)
    (Layout.product C.output (retainedCount K W p))
    (HeavyWorkspaceSender.retainedBlank K W p a) live offset pos w q)
    (restricted K W p used) c r hr b y A B ha hb h

variable {k t : ℕ} (pad : Operator D →ₗ[ℂ] Operator C.memory)
  (Q₀ : Plan (Option (Row (Coordinate C) w)) D k)

theorem inner_live
    (ok : Live (fun A B => A = pad B) (fun A B => A = pad B) id Q₀ t bare) :
    Live (fun A B => A = φ (pad B)) (fun A B => A = φ (pad B)) id Q₀ t wide := by
  intro A B ha hb h
  have z : (pad ∘ B) none = 0 := by simp [hb]
  have same : A = fun x => φ ((pad ∘ B) x) := by
    funext i
    cases i with
    | none => rw [ha,z,map_zero]
    | some i => exact h i
  rw [same]
  refine (pull_full C K W p a live offset pos w q c r hr b y (pad ∘ B) z).trans ?_
  exact congrArg φ (ok _ B z hb (fun _ => rfl))

theorem outer_live
    (ok : Live (fun A B => A = pad B) (fun A B => A = pad B) id Q₀ t bare) :
    Live (RecorderControllerRetain.relation K W p used pad)
      (RecorderControllerRetain.relation K W p used pad) id Q₀ t wide := by
  intro A B ha hb h
  have z : (pad ∘ B) none = 0 := by simp [hb]
  have pr : pull bare (pad ∘ B) = pad (eval Q₀ t [] B) :=
    ok _ B z hb (fun _ => rfl)
  unfold RecorderControllerRetain.relation
  rw [← pr]
  apply pull_restricted used C K W p a live offset pos w q c r hr b y A (pad ∘ B) ha z
  rintro (_ | i)
  · rw [ha,z]
    exact restrict_zero
  · exact h i

end
end OwfCommit.PivotCircuitBanksAction
