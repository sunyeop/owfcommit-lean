import OwfCommit.Arguments.OpeningDevices.API
import OwfCommit.Arguments.OpeningDevices.Request
import OwfCommit.Circuits.ControllerBounds.Test
import OwfCommit.Recording.ParentCircuit.Basic

/-! All short terminal inputs fit the physical parent bound beyond one public length. -/
namespace OwfCommit.OpeningDeviceDomainLimit

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmMul
open TargetReductionSchedule (Num)
open ResponseSamplerData (Access Serves)
open TargetReductionEnvelope (extend)
open RecorderControllerBudget (Budget)
open OpeningDevice (cover cover_budget)
open Filter
open WordAlgorithmGrowth
open OpeningDevice (Task Public Query)
open HonestSuffixCode (Point point)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open PublicHashKey (Index)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {A : SenderMachine.Program} {sign : Bool} {a : ℕ}
    {X : Type} {n b L : X → ℕ} {u : X → Word}
    (D : ∀ x, Task I f A sign a (n x) (b x))

theorem restrict (H : Public D n u L) {Y : Type} (p : Y → X) :
    Public (fun y => D (p y)) (n ∘ p) (u ∘ p) (L ∘ p) :=
  ⟨H.fit.restrict p,H.scale.restrict p,H.size.restrict p,H.width.restrict p,
    H.bound.restrict p,H.component.restrict p,H.copy.restrict p,H.site.restrict p,
    H.pick.restrict p,H.tape.restrict p,H.target.restrict p⟩

theorem small (C : Code I) (W : WidthCode d) (H : Public D n u L) :
    ∃ M, ∀ x, M ≤ n x → ∀ v : Point, (point v).length ≤ L x →
      ParentCircuit.limit A I f (n x) (D x).normal (D x).copy v.1 v.2 ≤ 2^(n x) := by
  obtain ⟨v,Q⟩ := Query.pack H.fit H.scale H.bound
  obtain ⟨T,U⟩ := HonestSuffixCode.fields (q := Query.val (L := L)) Q.base.fit Q.input
  have B := ParentCircuit.limit_code C W A (f := f)
    (normal := fun y : Query L => (D y.x).normal) (i := fun y => (D y.x).copy)
    Q.base.fit (Q.base.get H.size) (Q.base.get H.copy) T U
  obtain ⟨c,k,h⟩ := size Q.base.fit B
  have P : Poly id (fun n : ℕ => c*(n+1)^k) := ⟨c,k,fun _ => le_rfl⟩
  obtain ⟨M,large⟩ := eventually_atTop.mp (ControllerBoundTest.eventually_large P)
  exact ⟨M,fun x big q short => (h ⟨x,q,short⟩).trans (large _ big)⟩

end
end OwfCommit.OpeningDeviceDomainLimit
