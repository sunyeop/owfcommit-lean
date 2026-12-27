import OwfCommit.Hashing.TargetReduction.Envelope
import OwfCommit.Recording.TrialWires.FinalController
import OwfCommit.Extraction.HonestSuffix.Code

/-! Paired indices for the end of the post-IH measured run. -/
namespace OwfCommit.OpeningDevice

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmMul
open TargetReductionSchedule (Num)
open ResponseSamplerData (Access)
open TargetReductionEnvelope (extend)
open HonestSuffixCode (Point point)
open FiniteGateSet (basis)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r L : X → ℕ} {u : X → Word}

structure Query (L : X → ℕ) where
  x : X
  val : Point
  bound : (point val).length ≤ L x

abbrev scale (r : X → ℕ) (y : Query L) := r y.x

structure Packed (r : X → ℕ) (u : X → Word) (v : Query L → Word) : Prop where
  base : Access r u (scale r) v Query.x
  input : Computes (scale r) v (fun y => point y.val)
  access : ∀ {Y : Type} {s : Y → ℕ} {w : Y → Word} (a : Y → Query L),
    Access r u s w (fun i => (a i).x) →
    Computes s w (fun i => point (a i).val) → Access (scale r) v s w a

theorem Query.pack (H : Fits r u) (R : Num r u r) (B : Num r u L) :
    ∃ v : Query L → Word, Packed r u v := by
  obtain ⟨v,_,I,A,b⟩ := extend (Query.x (L:=L)) (fun y => point y.val) H R B Query.bound
  exact ⟨v,A,I,b⟩

variable {e m d : X → ℕ} {v : Query L → Word}

structure Slot (L e m d : X → ℕ) where
  query : Query L
  value : Fin (e query.x)
  site : Fin (m query.x)
  seed : Fin (2^d query.x)

abbrev cost (r : X → ℕ) (z : Slot L e m d) := r z.query.x

structure Local (r : X → ℕ) (v : Query L → Word) (w : Slot L e m d → Word) : Prop where
  base : Access (scale r) v (cost r) w Slot.query
  value : Num (cost r) w (fun z => z.value.val)
  site : Num (cost r) w (fun z => z.site.val)
  tape : Computes (cost r) w (fun z => List.ofFn ((basis _).symm z.seed))
  access : ∀ {Y : Type} {s : Y → ℕ} {a : Y → Word} (p : Y → Slot L e m d),
    Access (scale r) v s a (fun i => (p i).query) →
    Num s a (fun i => (p i).value.val) → Num s a (fun i => (p i).site.val) →
    Computes s a (fun i => List.ofFn ((basis _).symm (p i).seed)) →
    Access (cost r) w s a p

theorem Slot.pack (H : Packed r u v) (R : Num r u r)
    (E : Num r u e) (M : Num r u m) (D : Num r u d) :
    ∃ w : Slot L e m d → Word, Local r v w := by
  have A := H.base
  let f : Slot L e m d → Query L := Slot.query
  obtain ⟨v₁,h₁,N,A₁,b₁⟩ := extend f (digits fun z => z.value.val)
    A.fit (A.get R) (A.get E) (by
      intro z
      simp only [digits,StackProgramUnary.ones,List.length_replicate]
      exact z.value.isLt.le)
  have A' := A.trans A₁
  obtain ⟨v₂,h₂,B,A₂,b₂⟩ := extend id (digits fun z : Slot L e m d => z.site.val)
    h₁ (A'.get R) (A'.get M) (by
      intro z
      simp only [digits,StackProgramUnary.ones,List.length_replicate]
      exact z.site.isLt.le)
  have A'' := A'.trans A₂
  obtain ⟨v₃,_,W,A₃,b₃⟩ := extend id (fun z : Slot L e m d => List.ofFn ((basis _).symm z.seed))
    h₂ (A''.get R) (A''.get D) (by intro z; rw [List.length_ofFn]; exact le_rfl)
  refine ⟨v₃,⟨(A₁.trans A₂).trans A₃,A₃.get (A₂.get N),A₃.get B,W,?_⟩⟩
  intro Y s a p T U V W'
  exact b₃ p (b₂ p (b₁ p T U) V) W'

end
end OwfCommit.OpeningDevice
