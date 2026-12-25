import V19ResponderProofTrial

/-! Move the padded public selector outside both stages without discarding the conditional register. -/
namespace OwfCommit.V19ResponderProofBranch

open Filter NativeTargetHash
open V19PublicKey (Index)
open V19FairTapeMachine (Code append WidthCode)
open V19UniformInverter (backend)
open V19LengthProofRead (observe)
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open ProverInstruments V19HeavyParentInstrument V19UniformCollision
open V19UniformCollisionBackend V19ResponderProofTrial
open V19PendingSelection (decodePosition)
open PermutationDecoder (binary)

variable {F : Family} {n d : ℕ}

abbrev Choose (F : Family) (n : ℕ) := Bits (F.width n) → Index.Keys F n
abbrev Answer (F : Family) (n : ℕ) (M : Type) (d : ℕ) :=
  Index.Keys F n → Bits (F.width n) → M → Program (Option (Bits (F.width n))) d

def kernel {M : Type} (ρ : State d) (first : Program (Bits (F.width n) × M) d)
    (second : Answer F n M d) (choose : Choose F n) : PMF (Option (Bits (pairWidth F n))) :=
  (first.run ρ).bind fun p =>
    ((second (choose p.1.1) p.1.1 p.1.2).run p.2).map fun q => q.1.map (append p.1.1)

theorem joint_eq (a : Length F n) (choose : Choose F n) :
    joint a choose = kernel (F := F) (n := n) a.initial a.start a.respond choose := rfl

variable {J : ℕ} {M : Fin J → Type}

theorem padded (ρ : State d) (dummy : Bits (F.width n))
    (first : (j : Fin J) → Program (Bits (F.width n) × M j) d)
    (second : (j : Fin J) → Answer F n (M j) d) (choose : Choose F n) :
    kernel (F := F) (n := n) ρ (paddedFirst (F := F) (n := n) dummy first)
      (fun key x => paddedSecond (F := F) (n := n) fun j => second j key x) choose =
    (PMF.uniformOfFintype (Bits (Nat.clog 2 J))).bind fun t =>
      (decodePosition J (binary _ t)).elim (PMF.pure none)
        (fun j => kernel (F := F) (n := n) ρ (first j) (second j) choose) := by
  unfold kernel
  rw [paddedFirst,Program.run_continueWith,slotCoins_law,
    ← PermutationDecoder.map_uniform (binary _),PMF.map_comp,PMF.bind_map,PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext t
  simp only [Function.comp_apply]
  cases decodePosition J (binary _ t) with
  | none => simp [Program.run_pure,paddedSecond,PMF.pure_map]
  | some j =>
    simp only [Program.run_continueWith,Program.run_pure,PMF.bind_bind,PMF.pure_bind,Option.elim_some]
    rfl

end
end OwfCommit.V19ResponderProofBranch

