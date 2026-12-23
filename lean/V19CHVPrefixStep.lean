import V19CHVExecutionPrefix
import V19CHVContinuationStep

/-! Score a CHV step in the typed coordinates of the live forward prefix. -/
namespace OwfCommit.V19CHVPrefixStep

open ClassicalInteraction Matrix V19HeavyParentInstrument V19CHVGlobalPadding
open V19CHVExecutionPrefix V19CHVHistoryRouter V19CHVHistoryAdvance V19CHVBranchTransport
open V19CHVFullSpaceNode V19CHVRetainedTag V19CHVContinuationStep
open V19CHVAbsorbingHistory V19CHVPublicHistoryTrace V19CHVPublicFineRead
open scoped Classical

noncomputable section

attribute [local instance] nodeFintype
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {d : ℕ} {Q : Type} (P : (pos w : ℕ) → Q → Bits w → Program (Option (Bool × Q)) d)
  {r k p : ℕ} {q : Q} (bank : Bank (Slot P r k p q))

local notation "W" => Slot P r k p q
local notation "G" => Global P r k p q
local notation "J₀" => bankInjection P bank
local notation "atRows" => fun (site : Site Q) => P site.pos site.width site.coord
local notation "branch" => SourceRootReadout.branchOperator

section Prefix

variable {m pos : ℕ} {ctrl : Q} (t : Prefix P r k p q (m+1) pos ctrl)

local notation "n₁" => ((context P t).node (.inl ()))
local notation "site₁" => (⟨pos,k+m,ctrl⟩ : Site Q)
local notation "L₁" => P pos (k+m) ctrl

/-- Store the completed tag in the current slot of a forward prefix. -/
def writeTag : Workspace L₁ → Bank W
  | none => Function.update bank (depth P n₁) 0
  | some rec => put P bank t rec

end Prefix

private def workspaceAt (n : Node P r k p q) {site : Site Q}
    (equal : location P r k p q n = site) (s : Workspace (atRows site)) : Workspace (nodeRows P n) :=
  Option.map (Equiv.cast (congrArg (RecordAt P) equal)).symm s

@[simp] private theorem workspaceAt_refl (n : Node P r k p q) (s : Workspace (nodeRows P n)) :
    workspaceAt P n rfl s = s := by
  cases s <;> rfl

private theorem postBank_here {m pos : ℕ} {ctrl : Q} (t : Prefix P r k p q (m+1) pos ctrl)
    (s : Workspace (P pos (k+m) ctrl)) :
    postBank P bank (visited P (here P t)) (workspaceAt P (visited P (here P t)) (here_site P t) s) =
      writeTag P bank t s := by
  have law (n : Node P r k p q) (same : n = (context P t).node (.inl ()))
      (site : location P r k p q n = (⟨pos,k+m,ctrl⟩ : Site Q)) :
      postBank P bank n (workspaceAt P n site s) = writeTag P bank t s := by
    subst n
    cases s <;> rfl
  exact law _ (here_node P t) _

section Walk

variable (walk : Walk P r k p q)

local notation "n₀" => (visited P walk)
local notation "depth₀" => (depth P n₀)
local notation "H₀" => (transcript P walk)

private theorem rewind_at {site : Site Q} (equal : location P r k p q n₀ = site)
    (encoded : Encoded P bank (Context.initial P) walk) (blank : bank depth₀ = 0)
    (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2) (y : Bits (site.width+1)) (h : Bits site.width) (coin : Bool)
    (E : Matrix G G ℂ) (ρ : Operator d) (keep : ∀ v, Sectorwise (tagged P depth₀ v) E) :
    (E * embed (binaryKraus P H₀ η y h coin) (embed J₀ ρ)).trace =
      ∑ s : Workspace (atRows site),
        (pullback E (bankInjection P (postBank P bank n₀ (workspaceAt P n₀ equal s))) *
          branch (finishRow (atRows site) (rewind (atRows site) η hp hu y)).instrument ⟨h,coin,s⟩ ρ).trace := by
  subst site
  simp only [workspaceAt_refl]
  exact V19CHVContinuationStep.rewind_trace P bank walk encoded blank η hp hu y h coin E ρ keep

private theorem switch_at {site : Site Q} (equal : location P r k p q n₀ = site)
    (encoded : Encoded P bank (Context.initial P) walk) (blank : bank depth₀ = 0)
    (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2) (z : Bits (site.width+1)) (h : Bits site.width) (coin : Bool)
    (E : Matrix G G ℂ) (ρ : Operator d) (keep : ∀ v, Sectorwise (tagged P depth₀ v) E) :
    (E * embed (binaryKraus P H₀ η z h coin)
      (embed (recordKraus P H₀ η hp hu (some z)) (embed J₀ ρ))).trace =
      ∑ s : Workspace (atRows site),
        (pullback E (bankInjection P (postBank P bank n₀ (workspaceAt P n₀ equal s))) *
          branch (finishRow (atRows site) (V19CHVFullSpaceNode.switch (atRows site) η hp hu)).instrument
            ⟨some z,⟨h,coin,s⟩⟩ ρ).trace := by
  subst site
  simp only [workspaceAt_refl]
  exact V19CHVContinuationStep.switch_trace P bank walk encoded blank η hp hu z h coin E ρ keep

end Walk

section Forward

variable {m pos : ℕ} {ctrl : Q} (t : Prefix P r k p q (m+1) pos ctrl)

local notation "n₁" => ((context P t).node (.inl ()))
local notation "L₁" => P pos (k+m) ctrl
local notation "H₁" => wire P t

/-- The normal Rewind recurrence on a typed forward prefix. -/
theorem rewind_trace (stored : Stored P bank t) (blank : BlankFrom P bank (H₁).length)
    (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2) (y : Bits ((k+m)+1)) (h : Bits (k+m)) (coin : Bool)
    (E : Matrix G G ℂ) (ρ : Operator d) (keep : ∀ v, Sectorwise (tagged P (depth P n₁) v) E) :
    (E * embed (binaryKraus P H₁ η y h coin) (embed J₀ ρ)).trace =
      ∑ s : Workspace L₁, (pullback E (bankInjection P (writeTag P bank t s)) *
        branch (finishRow L₁ (rewind L₁ η hp hu y)).instrument ⟨h,coin,s⟩ ρ).trace := by
  have encoded := extend_encoded P bank t (.here m k pos ctrl) stored trivial
  have fresh : bank (depth P (visited P (here P t))) = 0 := by
    rw [here_node]
    exact blank _ (here_depth P t).ge
  have stable := (congrArg (fun n : Node P r k p q => ∀ v, Sectorwise (tagged P (depth P n) v) E)
    (here_node P t)).mpr keep
  simpa only [here_wire, postBank_here] using
    rewind_at P bank (here P t) (here_site P t) encoded fresh η hp hu y h coin E ρ stable

/-- The successful Record and Rewind recurrence on a typed forward prefix. -/
theorem switch_trace (stored : Stored P bank t) (blank : BlankFrom P bank (H₁).length)
    (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2) (z : Bits ((k+m)+1)) (h : Bits (k+m)) (coin : Bool)
    (E : Matrix G G ℂ) (ρ : Operator d) (keep : ∀ v, Sectorwise (tagged P (depth P n₁) v) E) :
    (E * embed (binaryKraus P H₁ η z h coin)
      (embed (recordKraus P H₁ η hp hu (some z)) (embed J₀ ρ))).trace =
      ∑ s : Workspace L₁, (pullback E (bankInjection P (writeTag P bank t s)) *
        branch (finishRow L₁ (V19CHVFullSpaceNode.switch L₁ η hp hu)).instrument ⟨some z,⟨h,coin,s⟩⟩ ρ).trace := by
  have encoded := extend_encoded P bank t (.here m k pos ctrl) stored trivial
  have fresh : bank (depth P (visited P (here P t))) = 0 := by
    rw [here_node]
    exact blank _ (here_depth P t).ge
  have stable := (congrArg (fun n : Node P r k p q => ∀ v, Sectorwise (tagged P (depth P n) v) E)
    (here_node P t)).mpr keep
  simpa only [here_wire, postBank_here] using
    switch_at P bank (here P t) (here_site P t) encoded fresh η hp hu z h coin E ρ stable

end Forward
end
end OwfCommit.V19CHVPrefixStep
