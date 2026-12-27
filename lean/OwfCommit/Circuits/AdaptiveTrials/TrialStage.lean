import OwfCommit.Simulation.Coherent.Stage

/-! The last controller evaluation retains the whole classical output
bank. Earlier ticks still erase the request after issuing its gates. -/
namespace OwfCommit.AdaptiveTrialStage

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open VerifierInputLoad (gatesOf)
open RoundSchedulePlan (pad Plan)
open ProverResponseLaw (insert)
open CoherentSimulationPad (zeros slice)
open CoherentSimulationPlace (Sync finish)
open CoherentSimulationScatter (desc)
open UniformWordMachine (Machine)
open CoherentSimulationShape (Setup bank reads work zeroes zeroes_len input input_length traceWord
  lead lead_length atState desc_state)
open CoherentSimulationLayout
open CoherentSimulationReport (payload payload_list two copied)
open CoherentSimulationLoad (Ready)
open CoherentSimulationAligned (widePort request)
open CoherentSimulationStage (Bounded state)
open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false

section Steps
variable {d : ℕ} (B : Setup) (M : Machine) (dim : 2^B.p = d)
    (P : Bits B.c → Plan d B.k) (Z : List (Bits B.k) → Bits (bank B))

structure Controls : Prop where
  ask : ∀ (x : Bits B.c) (h : List (Bits B.k)), h.length < B.t →
    Ready B M x h.length h (request B (gatesOf ((P x).word h)))
  clean : ∀ (x : Bits B.c) (h : List (Bits B.k)), h.length < B.t →
    ∀ v, Ready B M x h.length (h ++ [v]) (request B (gatesOf ((P x).word h)))
  done : ∀ (x : Bits B.c) (h : List (Bits B.k)), h.length = B.t →
    Ready B M x B.t h (payload B ((P x).accept h) (Z h))

variable (x : Bits B.c) (h : List (Bits B.k)) (lt : h.length < B.t) (ok : Controls B M P Z)

include lt ok in
theorem finish_step (v : Bits B.k) :
    run (advance B M ⟨h.length,lt⟩) *
      (run (load B M) * insert (widePort B M dim x h (gatesOf ((P x).word h)) v)) =
      insert (state B M dim x (h ++ [v])) := by
  have len : (h ++ [v]).length ≤ B.t := by simpa using lt
  rw [widePort,CoherentSimulationLoad.erase B M dim x lt.le len _ (ok.clean x h lt v)]
  rw [CoherentSimulationCounter.tick B M dim x ⟨h.length,lt⟩ len,state,List.length_append]
  rfl

include lt ok in
theorem one (size : Bounded B P) :
    run (stage B M ⟨h.length,lt⟩) * insert (state B M dim x h) =
      match (P x).word h with
      | none => insert (state B M dim x (h ++ [fun _ : Fin B.k => false]))
      | some W => ∑ i : Fin (2^W.env),
          insert (state B M dim x (h ++ [pad B.k ((basis W.env).symm i)])) * slice W i := by
  rw [stage,run_append,run_append,run_append,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]
  have prep := CoherentSimulationLoad.write B M dim x lt.le lt.le _ (ok.ask x h lt)
  rw [show state B M dim x h = atState B M dim false x h.length h (zeros _) from rfl,prep]
  have close := finish_step B M dim P Z x h lt ok
  cases status : (P x).word h with
  | none =>
    rw [status] at close
    simp only [gatesOf,Option.map_none,Option.getD_none] at close ⊢
    rw [CoherentSimulationAction.passive B M dim x h lt]
    exact close (zeros _)
  | some W =>
    obtain ⟨blank,fit,bound⟩ := size.bound x h lt W status
    rw [status] at close
    simp only [gatesOf,Option.map_some,Option.getD_some] at close ⊢
    rw [CoherentSimulationAction.active B M dim x h lt W blank fit bound,Matrix.mul_sum,Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Matrix.mul_assoc (run (load B M)),← Matrix.mul_assoc,close]

end Steps

variable (B : Setup) (M : Machine)
variable {d : ℕ} (dim : 2^B.p = d) (x : Bits B.c)
    {hist : List (Bits B.k)} (len : hist.length = B.t)

include len in
theorem sync (i : Fin d) (a : Bool) (z : Bits (bank B)) :
    Sync (readout B M) (List.ofFn (two false a)) (List.ofFn (two a a))
      (desc (atState B M dim false x B.t hist (payload B a z) i))
      (desc (atState B M dim a x B.t hist (payload B a z) i)) := by
  let middle := input B x B.t hist ++ zeroes (work B M)
  let tail := List.ofFn z ++ [false,false]
  have bitsEq := ((finish tail).part (n := 1) [a] [a] rfl rfl).gap middle
    (show middle.length = reads B + work B M by
      unfold middle
      rw [List.length_append,input_length B le_rfl x len.le,zeroes_len])
  have pair := (bitsEq.part (n := 1) [false] [a] rfl rfl).gap (lead B dim i) (lead_length ..)
  have view (x y : Bool) : List.ofFn (two x y) = [x,y] := rfl
  rw [desc_state B M dim false x le_rfl len.le,desc_state B M dim a x le_rfl len.le,view,view]
  simpa only [readout,traceWord,payload_list,tail,middle,List.append_assoc,List.cons_append,
    List.nil_append] using pair

include len in
theorem copy (a : Bool) (z : Bits (bank B)) :
    run (observe B M) * insert (atState B M dim false x B.t hist (payload B a z)) =
      insert (atState B M dim a x B.t hist (payload B a z)) := by
  ext b i : 1
  rw [OwfCommit.NativeResponseSectors.multiply_insert]
  exact CoherentSimulationScatter.transfer (sync B M dim x len i a z) _ _ _ (copied a) b

include len in
theorem verdict (a : Bool) (z : Bits (bank B)) (ok : CoherentSimulationLoad.Ready B M x B.t hist (payload B a z)) :
    run (conclude B M) * insert (atState B M dim false x B.t hist (zeros _)) =
      insert (atState B M dim a x B.t hist (payload B a z)) := by
  rw [conclude,run_append,Matrix.mul_assoc,CoherentSimulationLoad.write B M dim x le_rfl len.le _ ok,
    copy B M dim x len]

end
end OwfCommit.AdaptiveTrialStage
