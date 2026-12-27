import OwfCommit.Recording.TrialWires.FinalPhysical
import OwfCommit.Extraction.CandidateCheck.Controller

/-! Assemble the first and last fields of the source scheme. Each field
uses the assigned trial embedding, so tag layouts may depend on the
public slot, the stored score and the sampled seed. -/
namespace OwfCommit.TrialWireFinalController

open ClassicalInteraction RepairOperation TrialSubspace
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmGrowth
open WordAlgorithmFlush WordAlgorithmRelease
open ResponseSamplerData (Access Serves)
open SourceStopExecution.Recorder (Record)
open CandidateCheck (Scheme Controller)
open TrialWireFinalScheme (beginRun finalRun scheme)
open TrialWireFinalPhysical (whole sample full_serves)
open TrialWireFinalServe (Testable begin_serves final_serves)
open TrialSubspace.Emit (Decoder)
open MeasuredProgramSpec (record)
open scoped Classical

noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

structure Terminal (i g p k w : ℕ) where
  plan : Components (Record i g) (2^p) k
  read : Bits p → Option (Bits w)

structure Pair (i g p k w l m z : ℕ) where
  first : Fin l → Fin m → Fin z → Terminal i g p k w
  last : Terminal i g p k w
  target : Fin i → Bool
  fuel : ℕ
  room : p ≤ k

variable {i g p k w l m z T : ℕ} (B : Build T m l z p k) (C : Pair i g p k w l m z)

def program : Scheme (Bits w) m l z (2^p) k :=
  scheme B.script.steps
    (fun e c s => beginRun (whole p) (sample (C.first e c s).read)
      (C.first e c s).plan C.target C.fuel C.room)
    (finalRun (whole p) (sample C.last.read) C.last.plan C.room)

theorem bounds (H : B.Fits) : (program B C).Bounds := by
  apply TrialWireFinalScheme.bounds
  exact ⟨H.estimate,coins_bounded _ H.seed,H.operation⟩

section Uniform

variable {X : Type} {r indices fp width limit bits est padded seeds stops : X → ℕ}
    {u : X → Word}
    {A : ∀ x, Build (stops x) (padded x) (est x) (seeds x) (width x) (limit x)}
    {S : ∀ x, Pair (indices x) (fp x) (width x) (limit x) (bits x) (est x) (padded x) (seeds x)}
    {label : ∀ x, Record (indices x) (fp x) → Word}

theorem generated (fit : Fits r u) (H : Available A r u)
    (N : Computes r u (digits bits)) (F : Computes r u (digits fun x => (S x).fuel))
    (test : Testable r u label (fun x => (S x).target))
    (endPrograms : Programs r u (fun x => (S x).last.plan) label)
    (endRead : Decoder r u (fun x => (S x).last.read) (fun _ => record))
    (beg : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (a : Y → X)
      (e : ∀ j, Fin (est (a j))) (c : ∀ j, Fin (padded (a j))) (b : ∀ j, Fin (seeds (a j))),
      Access r u s v a → Computes s v (digits fun j => (e j).val) →
      Computes s v (digits fun j => (c j).val) →
      Computes s v (fun j => List.ofFn ((route (A (a j)).seedEq).symm (b j))) →
      Programs s v (fun j => ((S (a j)).first (e j) (c j) (b j)).plan) (fun j => label (a j)) ∧
      Decoder s v (fun j => ((S (a j)).first (e j) (c j) (b j)).read) (fun _ => record)) :
    Controller (fun x => program (A x) (S x)) A r u where
  available := H
  same _ := rfl
  size := N
  firstTime := plus fit (number fit 1) (plus fit (number fit 1)
    (plus fit (number fit 1) (plus fit (repair_time fit F) (number fit 1))))
  lastTime := number fit 2
  last := final_serves fit H.width endPrograms
    (full_serves fit H.memory H.width (fun x => (S x).room) endRead)
  first := by
    intro Y s v a e c b G E Cb P
    obtain ⟨M,R⟩ := beg a e c b G E Cb P
    have localTest : Testable s v (fun j => label (a j)) (fun j => (S (a j)).target) := by
      intro L sl vl f z U val
      exact test _ z (G.trans U) val
    exact begin_serves G.fit (G.get H.width) (G.get N) (G.get F) M localTest
      (full_serves G.fit (G.get H.memory) (G.get H.width) (fun j => (S (a j)).room) R)

end Uniform
end
end OwfCommit.TrialWireFinalController
