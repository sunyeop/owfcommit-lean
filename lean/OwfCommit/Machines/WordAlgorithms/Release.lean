import OwfCommit.Machines.WordAlgorithms.Calc
import OwfCommit.Machines.WordAlgorithms.Move
import OwfCommit.Machines.StackPrograms.Compose

/-! Export register routines as finite machines and compose word-producing routines. -/
namespace OwfCommit.WordAlgorithmRelease

open UniformWordMachine StackProgramCode StackProgramBranches StackProgramUnary
local infixr:62 " ▷ₛ " => StackProgramCode.seq
open StackProgramLower
open StackProgramRoute
open WordAlgorithmFinite WordAlgorithmGrowth
open WordAlgorithmCalc WordAlgorithmMove StackProgramCompose
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r : X → ℕ} {u v : X → Word}

theorem machine (a : Computes r u v) (bound : Fits r v) :
    ∃ M : Machine, ∀ x, Outputs M (r x) (u x) (v x) := by
  obtain ⟨t,p,c⟩ := a
  obtain ⟨B,run⟩ := c 0 1 (by decide)
  have size : Poly r (fun x => (v x).length) := bound
  obtain ⟨a,b,budget⟩ := (p.add (((const r 2).mul size).add (const r 1))).add (const r 1)
  obtain ⟨P,comp⟩ := lower_nat (B ▷ₛ emitAll 0)
  refine ⟨⟨P,a,b⟩,fun x => ?_⟩
  have free : Vacant (init 0 (u x)) 1 := by
    intro j hj
    simp only [init,ite_eq_right (by omega : j ≠ 0)]
  have calcRun := run x _ (by simp [init]) free
  have last := emitAll_run (σ := wr (init 0 (u x)) 0 (v x)) (s := 0) (u := v x) (wr_self ..)
  obtain ⟨ans,h,e⟩ := comp (calcRun.thenDo last)
  exact ⟨ans,P.run_more_fuel h (budget x),e⟩

theorem erase (p : Fits r u) : Computes r u (fun _ => []) := by
  refine ⟨_,((const r 2).mul p).add (const r 1),?_⟩
  exact fun s _ _ => ⟨remove s,fun _ _ src _ => remove_run src⟩

def putWord (s : ℕ) : Word → Proc
  | [] => idle ℕ
  | b::bs => putWord s bs ▷ₛ put s b

theorem putWord_run (s : ℕ) (w : Word) (σ : Mem) :
    Runs (putWord s w) σ (wr σ s (w ++ σ s)) [] (w.length+1) := by
  induction w with
  | nil =>
    rw [List.nil_append,wr_source]
    exact idle_run σ
  | cons b w ih =>
    have step := ih.thenDo (put_run _ s b)
    change Runs _ _ (wr (wr σ s (w ++ σ s)) s (b :: wr σ s (w ++ σ s) s)) _ _ at step
    rw [wr_self,wr_twice] at step
    exact step

theorem putConst (r : X → ℕ) (u : X → Word) (w : Word) :
    Computes r u (fun x => w ++ u x) := by
  refine ⟨_,const r (w.length+1),fun s _ _ => ⟨putWord s w,?_⟩⟩
  intro x σ src _
  dsimp only
  rw [← src]
  exact putWord_run ..

theorem literal (p : Fits r u) (w : Word) : Computes r u (fun _ => w) := by
  have h := (erase p).seq (putConst r _ w)
  exact h.output (fun _ => List.append_nil _)

theorem append {w : X → Word} (a : Computes r u v) (b : Computes r u w)
    (p : Fits r u) (q : Fits r v) : Computes r u (fun x => v x ++ w x) := by
  obtain ⟨ta,pa,ha⟩ := a
  obtain ⟨tb,pb,hb⟩ := b
  have c1 := ((const r 5).mul p).add (const r 2)
  have c2 := ((const r 4).mul q).add (const r 2)
  refine ⟨_,((c1.add pa).add pb).add c2,?_⟩
  intro s k lt
  obtain ⟨A,ap⟩ := ha k (k+1) (by omega)
  obtain ⟨B,bp⟩ := hb s (k+1) (by omega)
  refine ⟨((duplicate s (k+1) k ▷ₛ A) ▷ₛ B) ▷ₛ prepend k (k+1) s,?_⟩
  intro x σ src free
  have d := duplicate_run (by omega : s ≠ k+1) (by omega : s ≠ k) (by omega : k+1 ≠ k)
    src (free _ (by omega))
  rw [free k le_rfl,List.append_nil] at d
  have left := d.thenDo (ap x _ (wr_self ..) (free.push _))
  rw [wr_twice] at left
  have right := left.thenDo (bp x _ (by simp [src,ne_of_lt lt]) (free.push _))
  let τ := wr (wr σ k (v x)) s (w x)
  have room : τ (k+1) = [] := by simp [τ,show k+1 ≠ s by omega,free (k+1) (by omega)]
  have done := right.thenDo (prepend_run (σ := τ) (x := v x) (by omega : k ≠ k+1)
    (by omega : k ≠ s) (by omega : k+1 ≠ s) (by simp [τ,ne_of_gt lt]) room)
  unfold τ at done
  rw [wr_self,wr_comm (wr σ k (v x)) (ne_of_lt lt),wr_twice,
    wr_twice,same_empty (free k le_rfl)] at done
  exact done

end OwfCommit.WordAlgorithmRelease
