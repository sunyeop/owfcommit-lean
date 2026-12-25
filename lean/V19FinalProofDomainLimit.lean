import V19FinalProofAPI
import V19FinalProofRequest
import V19FiniteProofTest
import V19ParentProof

/-! All short terminal inputs fit the physical parent bound beyond one public length. -/
namespace OwfCommit.V19FinalProofDomainLimit

open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin V19RoutineProofMul
open V19TargetProofSchedule (Num)
open V19ResponderProofData (Access Serves)
open V19TargetProofEnvelope (extend)
open V19RecordProofBudget (Budget)
open V19FinalProof (cover cover_budget)
open Filter
open V19RoutineProofGrowth
open V19FinalProof (Task Public Query)
open V19TailProofCode (Point point)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19PublicKey (Index)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule V19Abort.rule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {A : V19UniformSender.Program} {sign : Bool} {a : ℕ}
    {X : Type} {n b L : X → ℕ} {u : X → Word}
    (D : ∀ x, Task I f A sign a (n x) (b x))

theorem restrict (H : Public D n u L) {Y : Type} (p : Y → X) :
    Public (fun y => D (p y)) (n ∘ p) (u ∘ p) (L ∘ p) :=
  ⟨H.fit.restrict p,H.scale.restrict p,H.size.restrict p,H.width.restrict p,
    H.bound.restrict p,H.component.restrict p,H.copy.restrict p,H.site.restrict p,
    H.pick.restrict p,H.tape.restrict p,H.target.restrict p⟩

theorem small (C : Code I) (W : WidthCode d) (H : Public D n u L) :
    ∃ M, ∀ x, M ≤ n x → ∀ v : Point, (point v).length ≤ L x →
      V19ParentProof.limit A I f (n x) (D x).normal (D x).copy v.1 v.2 ≤ 2^(n x) := by
  obtain ⟨v,Q⟩ := Query.pack H.fit H.scale H.bound
  obtain ⟨T,U⟩ := V19TailProofCode.fields (q := Query.val (L := L)) Q.base.fit Q.input
  have B := V19ParentProof.limit_code C W A (f := f)
    (normal := fun y : Query L => (D y.x).normal) (i := fun y => (D y.x).copy)
    Q.base.fit (Q.base.get H.size) (Q.base.get H.copy) T U
  obtain ⟨c,k,h⟩ := size Q.base.fit B
  have P : Poly id (fun n : ℕ => c*(n+1)^k) := ⟨c,k,fun _ => le_rfl⟩
  obtain ⟨M,large⟩ := eventually_atTop.mp (V19FiniteProofTest.eventually_large P)
  exact ⟨M,fun x big q short => (h ⟨x,q,short⟩).trans (large _ big)⟩

end
end OwfCommit.V19FinalProofDomainLimit

