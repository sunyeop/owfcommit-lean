import NativeSenderOpening
import V19PreKeyExecution

/-! The pre-key law for the actual finite quantum sender execution. -/
namespace OwfCommit.V19SenderPreKey

open NativeSenderOpening PrefixExecution ProverInstruments TwoPhaseCommitment
open V19KeyInjection
open scoped Classical
noncomputable section

variable (C : Circuit)

abbrev Private := C.Control × State C.memory

/-- Report the same instrument outcome and posterior as the opening
experiment. Honest receiver messages are available in the next transcript. -/
def machine : V19PreKeyExecution.Machine (Private C) where
  initial := PMF.pure (C.control,C.initial)
  send t st := ((C.send t.length t st.1).run st.2).map fun
    | none => (none,st)
    | some (m,post) => (some m,post)
  receive _ _ _ st := PMF.pure st

variable (P : BitProtocol) (n : ℕ) (live : Transcript → Bool)

/-- Use a single fixed tape in the same sender process. -/
def onTape (tape : Bits (P.receiverCoins n)) : Process (Position C P n) :=
  { process C P n live with initial := PMF.pure (start C P n tape) }

theorem run_mixture (k : ℕ) :
    (process C P n live).run k =
      (PMF.uniformOfFintype (Bits (P.receiverCoins n))).bind fun tape => (onTape C P n live tape).run k := by
  induction k with
  | zero =>
    simp only [Process.run,process,onTape,PMF.pure_map,PMF.map_comp]
    exact (PMF.bind_pure_comp _ _).symm
  | succ k ih =>
    rw [Process.run,ih,PMF.bind_bind]
    rfl

private def position (tape : Bits (P.receiverCoins n)) (s : V19PreKeyExecution.Snapshot (Private C)) :
    Option (Position C P n) :=
  if s.senderLive && live s.history then
    some ⟨tape,s.history,s.privateState.1,s.privateState.2⟩
  else none

theorem run_onTape (initial : live [] = true) (tape : Bits (P.receiverCoins n)) (k : ℕ) :
    ((machine C).run live (P.reply n tape) k).map (position C P n live tape) =
      (onTape C P n live tape).run k := by
  induction k with
  | zero => simp [V19PreKeyExecution.Machine.run,machine,Process.run,onTape,position,start,initial,PMF.pure_map]
  | succ k ih =>
    rw [V19PreKeyExecution.Machine.run,PMF.map_bind,Process.run,← ih,PMF.bind_map]
    apply PMF.bindOnSupport_eq_bind _ _ |>.symm.trans ?_
    rw [← PMF.bindOnSupport_eq_bind]
    congr 1
    funext s supported
    change (((machine C).step live (P.reply n tape) s).map (position C P n live tape)) =
      (onTape C P n live tape).advance k (position C P n live tape s)
    by_cases go : (s.senderLive && live s.history) = true
    · let p : Position C P n := ⟨tape,s.history,s.privateState.1,s.privateState.2⟩
      have mapped : position C P n live tape s = some p := by simp only [position,go,ite_true,p]
      have fromTape : some p ∈ ((onTape C P n live tape).run k).support := by
        rw [← ih]
        exact (PMF.mem_support_map_iff _ _ _).mpr ⟨s,supported,mapped⟩
      have fromProcess : some p ∈ ((process C P n live).run k).support := by
        rw [run_mixture]
        exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨tape,by simp,fromTape⟩
      have len : s.history.length = k :=
        ((reached_iff_support C P n live k p).mpr fromProcess).length
      rw [mapped,Process.advance,V19PreKeyExecution.Machine.step,ite_eq_left go]
      simp only [machine,len,PMF.bind_map,PMF.map_bind,PMF.pure_map,onTape,process]
      rw [← PMF.bind_pure_comp]
      congr 1
      funext result
      rcases result with _ | ⟨m,c,ρ⟩
      · simp [position,NativeSenderOpening.reply,PMF.pure_map]
      · simp [position,NativeSenderOpening.reply,exchange,p,PMF.pure_map]
        rfl
    · simp [V19PreKeyExecution.Machine.step,go,position,Process.advance,PMF.pure_map]

/-- Forget the hidden tape while retaining the public transcript, control
and exact conditional quantum state on each live branch. -/
def observe : Option (Position C P n) → Option (Transcript × Private C)
  | none => none
  | some p => some (p.transcript,p.control,p.state)

def observeSnapshot (s : V19PreKeyExecution.Snapshot (Private C)) :
    Option (Transcript × Private C) :=
  if s.senderLive && live s.history then some (s.history,s.privateState) else none

theorem observe_onTape (initial : live [] = true) (tape : Bits (P.receiverCoins n)) (k : ℕ) :
    ((onTape C P n live tape).run k).map (observe C P n) =
      ((machine C).run live (P.reply n tape) k).map (observeSnapshot C live) := by
  rw [← run_onTape C P n live initial,PMF.map_comp]
  congr 1
  funext s
  by_cases go : (s.senderLive && live s.history) = true <;> simp [position,observe,observeSnapshot,go]

section V19

variable (A : Schedule) (R : PublicStop.Rule) (i : Fin (A.copies.count n))

private abbrev stopped := R.protocol A.copies.protocol

/-- The pre-key circuit invocation and all live posteriors have the same
law for any injected key at or before its first possible transmission. -/
theorem run_before (normal : A.normal n = true)
    (key other : Bits (A.setup n).keyWidth) (z : Rest A n i) (k : ℕ)
    (early : k ≤ V19PreKeyExecution.boundary A n i) :
    ((onTape C (stopped A R) n (R.valid n) (inject A n i key z)).run k).map (observe C (stopped A R) n) =
      ((onTape C (stopped A R) n (R.valid n) (inject A n i other z)).run k).map (observe C (stopped A R) n) := by
  have initial : R.valid n [] = true := rfl
  have step := V19PreKeyExecution.run_before A n i (machine C) R normal (R.valid n) key other z k early
  exact (observe_onTape C (stopped A R) n (R.valid n) initial (inject A n i key z) k).trans
    ((congrArg (PMF.map (observeSnapshot C (R.valid n))) step).trans
      (observe_onTape C (stopped A R) n (R.valid n) initial (inject A n i other z) k).symm)

/-- Under the actual receiver randomness, the key is independent of the
pre-key transcript and its posterior, jointly with all remaining coins.
Abort is kept as an outcome of the same law. -/
theorem uniform_preKey_law (normal : A.normal n = true)
    (fixed : Bits (A.setup n).keyWidth) (k : ℕ)
    (early : k ≤ V19PreKeyExecution.boundary A n i) :
    ((PMF.uniformOfFintype (Tape A n)).bind fun tape =>
      ((onTape C (stopped A R) n (R.valid n) tape).run k).map
        (fun p => ((layout A n i tape).1,(layout A n i tape).2,observe C (stopped A R) n p))) =
    ((PMF.uniformOfFintype (Bits (A.setup n).keyWidth)).bind fun key =>
      (PMF.uniformOfFintype (Rest A n i)).bind fun z =>
        ((onTape C (stopped A R) n (R.valid n) (inject A n i fixed z)).run k).map
          (fun p => (key,z,observe C (stopped A R) n p))) := by
  have physical := V19PreKeyExecution.uniform_preKey_law A n i (machine C) R normal (R.valid n) fixed k early
  let report := fun (x : Bits (A.setup n).keyWidth × Rest A n i × V19PreKeyExecution.Snapshot (Private C)) =>
    (x.1,x.2.1,observeSnapshot C (R.valid n) x.2.2)
  have pushed := congrArg (fun μ => PMF.map report μ) physical
  simp only [PMF.map_bind,PMF.map_comp,Function.comp_def,report] at pushed
  have apply_observe (tape : Tape A n) (key : Bits (A.setup n).keyWidth) (z : Rest A n i) :
      ((onTape C (stopped A R) n (R.valid n) tape).run k).map
        (fun p => (key,z,observe C (stopped A R) n p)) =
      ((machine C).run (R.valid n) ((stopped A R).reply n tape) k).map
        (fun s => (key,z,observeSnapshot C (R.valid n) s)) := by
    change ((onTape C (stopped A R) n (R.valid n) tape).run k).map
        ((fun p => (key,z,p)) ∘ observe C (stopped A R) n) =
      ((machine C).run (R.valid n) ((stopped A R).reply n tape) k).map
        ((fun p => (key,z,p)) ∘ observeSnapshot C (R.valid n))
    rw [← PMF.map_comp,← PMF.map_comp]
    have initial : R.valid n [] = true := rfl
    exact congrArg (PMF.map (fun p => (key,z,p)))
      (observe_onTape C (stopped A R) n (R.valid n) initial tape k)
  simp_rw [apply_observe]
  exact pushed

end V19

end
end OwfCommit.V19SenderPreKey
