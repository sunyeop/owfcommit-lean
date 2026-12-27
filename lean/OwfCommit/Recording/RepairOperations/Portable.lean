import OwfCommit.Recording.RepairOperations.Serve
import OwfCommit.Recording.RepairOperations.Kernels

/-! Rebase the two local routines on any caller's input, then implement
the scheduled source with the same bound and one-bit output format. -/
namespace OwfCommit.RepairOperation

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmGrowth
open ProverInitializationTape (Tape)
open ProverInitializationScript (History)
open ResponseSamplerData (Access Serves)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r p k T m l g : X → ℕ} {u : X → Word}
  (A : ∀ x, Build (T x) (m x) (l x) (g x) (p x) (k x))

structure Portable (r : X → ℕ) (u : X → Word) : Prop where
  memory : Computes r u (digits p)
  width : Computes r u (digits k)
  count : Computes r u (digits T)
  slots : Computes r u (digits m)
  stopBits : Computes r u (digits fun x => (A x).positionBits)
  slotBits : Computes r u (digits fun x => (A x).slotBits)
  seedBits : Computes r u (digits fun x => (A x).seedBits)
  estimateTime : Computes r u (digits fun x => (A x).estimateTime)
  operationTime : Computes r u (digits fun x => (A x).operationTime)
  estimate : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (a : Y → X) {t : ∀ i, History (k (a i))},
    Access r u s v a → Tape s v t → EstimateInfo (fun i => A (a i)) s v t
  operation : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (a : Y → X)
      {t : ∀ i, History (k (a i))} (e : ∀ i, Fin (l (a i))) (c : ∀ i, Fin (m (a i)))
      (z : ∀ i, Fin (g (a i))),
    Access r u s v a → Computes s v (digits fun i => (e i).val) →
    Computes s v (digits fun i => (c i).val) →
    Computes s v (fun i => List.ofFn ((route (A (a i)).seedEq).symm (z i))) →
    Tape s v t → BitResult s v (fun i => (A (a i)).operation (e i) (c i) (z i)) t

variable {A}

theorem Portable.kernels (K : Portable A r u) {Y : Type} {s : Y → ℕ} {v : Y → Word}
    (a : Y → X) (R : Access r u s v a) : Kernels (fun i => A (a i)) s v where
  memory := R.get K.memory
  count := R.get K.count
  slots := R.get K.slots
  stopBits := R.get K.stopBits
  slotBits := R.get K.slotBits
  seedBits := R.get K.seedBits
  estimateTime := R.get K.estimateTime
  operationTime := R.get K.operationTime
  estimate := by
    intro Z b w t h read H
    exact K.estimate (fun i => a (b i)) (R.trans (b := b) ⟨h,self _,read⟩) H
  operation := by
    intro W b w t e c z h read E C Z H
    exact K.operation (fun i => a (b i)) e c z (R.trans (b := b) ⟨h,self _,read⟩) E C Z H

theorem Portable.serves (K : Portable A r u) :
    Serves r u (fun x => (A x).script.plan) (fun x => (A x).script.time) (fun _ b => [b]) :=
  RepairOperation.serves K.width (fun a R => (K.kernels a R).driver R.fit)

end
end OwfCommit.RepairOperation
