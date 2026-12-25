import V19HeavyReflectedMarginal
import V19EndProofEffects

/-! Extend a terminal opening row by an arbitrary retained workspace.
The header is parsed from the same transcript on both circuits. -/
namespace OwfCommit.V19EndLiftProof
open ClassicalInteraction Matrix NativeSenderOpening ProverInstruments V19HeavyWorkspaceSender
open V19UniformCollisionReadout V19PhysicalReadout V19PublicKey V19EndProofEffects
open V19HeavyParentInstrument V19PropagateProof V19ResponderProofEmbed
open V19HeavyWorkspaceReflection V19InstrumentReflection V19ReadInstrument
open V19NativeTrial (phaseProduct)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open private OwfCommit.V19HeavyReflectedMarginal.project
  OwfCommit.V19HeavyReflectedMarginal.diagonal_extend
  OwfCommit.V19HeavyReflectedMarginal.system_expanded from V19HeavyReflectedMarginal
open V19HeavyReflectedMarginal

section Matrix
variable {d e w u : ℕ} (B : Layout d w)

theorem phase_extend (labels : List (Fin d → Bool)) (j : ℕ) :
    phaseProduct (labels.map (fun b => b ∘ OwfCommit.V19HeavyReflectedMarginal.project B)) j = B.extend B (phaseProduct labels j) := by
  induction labels generalizing j with
  | nil => simp [phaseProduct]
  | cons b labels ih =>
    cases j with
    | zero => simp [phaseProduct]
    | succ j =>
      rw [List.map_cons,phaseProduct,phaseProduct,ih,Layout.extend_mul B B B]
      exact congrArg (fun M => B.extend B (phaseProduct labels j) * M)
        (OwfCommit.V19HeavyReflectedMarginal.diagonal_extend B (fun a => if b a then (-1 : ℂ) else 1))

theorem system_select (m : ℕ) (g : Fin d → Bool) (h : Fin B.dim → Bool)
    (ok : ∀ a, h a = g (OwfCommit.V19HeavyReflectedMarginal.project B a)) :
    EdgeDephasing.selectionProjector (h ∘ (system : Fin (B.dim*m) → Fin B.dim)) =
    (expanded B m).extend (expanded B m)
      (EdgeDephasing.selectionProjector (g ∘ (system : Fin (d*m) → Fin d))) := by
  rw [selection_layout]
  apply congrArg EdgeDephasing.selectionProjector
  funext a
  exact (ok _).trans (congrArg g (OwfCommit.V19HeavyReflectedMarginal.system_expanded B a))

theorem channel_pull (E : Layout e w) (K : OutputChannel.Channel d e) (M : Operator e) :
    (channel B E K).pullback (E.extend E M) = B.extend B (K.pullback M) := by
  change (∑ j, (B.extend E (K.kraus j))ᴴ * E.extend E M * B.extend E (K.kraus j)) = _
  simp only [Layout.extend_adj,← Layout.extend_mul,← Layout.extend_sum,OutputChannel.Channel.pullback]

end Matrix

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) {w : ℕ} (memory : Layout C.memory w) (opening : Layout C.output w)
  (blank : Fin w) (R : PublicStop.Rule) (n : ℕ)
  (i : Fin ((V19Grid.schedule I.wire f).copies.count n)) (L : Implementation C)
  (negate : Bool) (positive : 1 ≤ n)

local notation "A" => V19Grid.schedule I.wire f
local notation "P" => R.protocol (A).copies.protocol
local notation "C₊" => circuit C memory opening blank
local notation "L₊" => implementation C memory opening blank L

def enlarge (p : Position C P n) : Position C₊ P n :=
  ⟨p.tape,p.transcript,p.control,memory.initialized blank p.state⟩

local notation "up" => enlarge I f C memory opening blank R n

def enlargeRow (p : Position C P n)
    (D : V19OpeningReadout.Row A R n i (localTest C P n p)) :
    V19OpeningReadout.Row A R n i (localTest C₊ P n (up p)) :=
  ⟨D.transcript,fun x => D.transcript_eq (OwfCommit.V19HeavyReflectedMarginal.project opening x),D.normal,D.head,D.header,
    D.first,D.seed,D.mask,D.packet⟩

local notation "row₊" => enlargeRow I f C memory opening blank R n i

theorem parse (p : Position C P n) :
    V19SenderCollision.parse A R C₊ n i (up p) =
      (V19SenderCollision.parse A R C n i p).map (row₊ p) := by
  unfold V19SenderCollision.parse
  dsimp only [enlarge]
  split
  · repeat' split
    all_goals first | rfl | grind | skip
    rename_i head h1 f1 seed mask m1 other h2 f2 s t m2
    cases Option.some.inj (h1.symm.trans h2)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (m1.symm.trans m2))
    rfl
  · rfl

theorem labels (p : Position C P n) :
    (A).copies.honestOpening.shareLabels (localTest C₊ P n (up p)) n =
    ((A).copies.honestOpening.shareLabels (localTest C P n p) n).map
      (fun b => b ∘ OwfCommit.V19HeavyReflectedMarginal.project opening) := by
  unfold HonestOpeningRealization.shareLabels
  rw [List.map_ofFn]
  rfl

theorem pick (p : Position C P n)
    (D : V19OpeningReadout.Row A R n i (localTest C P n p))
    (b : Bool) (x : Fin opening.dim) :
    (row₊ p D).pick b x = D.pick b (OwfCommit.V19HeavyReflectedMarginal.project opening x) := by
  rw [← V19OpeningReadout.Row.pick_eq,← V19OpeningReadout.Row.pick_eq]
  rfl

end
end OwfCommit.V19EndLiftProof
