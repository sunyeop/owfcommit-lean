import OwfCommit.Binding.NativeSenderOpening

/-! Retain the native send outcomes in classical control. Forgetting
them restores the actual interaction, and replay uses only the public
transcript and the saved instrument outcome indices. -/
namespace OwfCommit.NPOutcomeHistory

open ClassicalInteraction ProverInstruments NativeSenderOpening PrefixExecution
open scoped Classical

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def logAction {A : Type} {d : ℕ} (step : Action A d) (saved : List ℕ) : Action (A × List ℕ) d where
  outcomes := step.outcomes
  instrument := step.instrument
  report i := (step.report i).map fun (word,c) => (word,(c,saved ++ [i.val]))

/-- Record precisely the instrument index that produced each send.
The added register is classical and is never read by the original gates. -/
def log (C : Circuit) : Circuit where
  memory := C.memory
  output := C.output
  Control := C.Control × List ℕ
  control := (C.control,[])
  initial := C.initial
  send j t data := logAction (C.send j t data.1) data.2
  prepare t data := C.prepare t data.1
  bit t data := C.bit t data.1
  witness t data := C.witness t data.1
  distinguish t data := C.distinguish t data.1

variable (C : Circuit) (P : BitProtocol) (n : ℕ) (live : Transcript → Bool)

/-- Erase the log while retaining the original receiver tape, transcript,
control and posterior state. -/
def forget (p : Position (log C) P n) : Position C P n :=
  ⟨p.tape,p.transcript,p.control.1,p.state⟩

private theorem report_log (p : Position (log C) P n) (j : ℕ)
    (i : Fin ((log C).send j p.transcript p.control).outcomes) :
    let A := C.send j p.transcript p.control.1
    let a : Fin A.outcomes := i
    report (log C) P n p j i =
      (A.report a).map fun (m,c) => (m,(c,p.control.2 ++ [a.val]),A.posterior p.state a) := by
  dsimp only
  change (((C.send j p.transcript p.control.1).report i).map _).map _ = _
  rw [Option.map_map]
  rfl

private theorem step_forget (j : ℕ) (p : Position (log C) P n) :
    ((process (log C) P n live).step j p).map (Option.map (forget C P n)) =
      (process C P n live).step j (forget C P n p) := by
  rw [step_outcomes, step_outcomes, PMF.map_comp]
  let A := C.send j p.transcript p.control.1
  change (A.outcomeLaw p.state).map _ = (A.outcomeLaw p.state).map _
  apply congrArg (fun f => (A.outcomeLaw p.state).map f)
  funext i
  simp only [Function.comp_apply, report_log]
  change Option.map (forget C P n) (reply (log C) P n live p
    ((A.report i).map fun (m,c) => (m,(c,p.control.2 ++ [i.val]),A.posterior p.state i))) =
      reply C P n live (forget C P n p) ((A.report i).map fun (m,c) => (m,c,A.posterior p.state i))
  rcases A.report i with _ | ⟨word,c⟩
  · rfl
  · by_cases ok : live (p.transcript ++ [(word,P.reply n p.tape p.transcript word)]) = true <;>
      simp [reply, exchange, forget, ok]

/-- The full measured run, including its abort mass, is unchanged by
retaining the record of instrument outcomes. -/
theorem run_forget (k : ℕ) :
    (((process (log C) P n live).run k).map (Option.map (forget C P n))) = (process C P n live).run k := by
  induction k with
  | zero =>
    simp only [Process.run, process, PMF.map_comp]
    rfl
  | succ k ih =>
    rw [Process.run, Process.run, PMF.map_bind, ← ih, PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext p
    rcases p with _ | p
    · simp [Process.advance, PMF.pure_map]
    · exact step_forget C P n live k p

private def replayFrom (j : ℕ) (past : Transcript) (c : C.Control) (ρ : State C.memory) :
    Transcript → List ℕ → Option (C.Control × State C.memory)
  | [], [] => some (c,ρ)
  | (word,answer)::tail, i::rest =>
    let A := C.send j past c
    if h : i < A.outcomes then
      match A.report ⟨i,h⟩ with
      | none => none
      | some (sent,next) =>
        if sent = word then
          replayFrom (j+1) (past ++ [(word,answer)]) next (A.posterior ρ ⟨i,h⟩) tail rest
        else none
    else none
  | _, _ => none

/-- Reconstruct the control and conditional state from the original
circuit and the chronological send outcomes on the supplied transcript. -/
def replay (t : Transcript) (indices : List ℕ) : Option (C.Control × State C.memory) :=
  replayFrom C 0 [] C.control C.initial t indices

private theorem replayFrom_append (j : ℕ) (past : Transcript) (c : C.Control) (ρ : State C.memory)
    (t tail : Transcript) (indices rest : List ℕ) (next : C.Control) (σ : State C.memory)
    (reached : replayFrom C j past c ρ t indices = some (next,σ)) :
    replayFrom C j past c ρ (t++tail) (indices++rest) =
      replayFrom C (j+t.length) (past++t) next σ tail rest := by
  induction t generalizing j past c ρ indices with
  | nil =>
    cases indices with
    | nil =>
      have same : (c,ρ) = (next,σ) := Option.some.inj reached
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      simp
    | cons i is => simp [replayFrom] at reached
  | cons packet t ih =>
    rcases packet with ⟨word,answer⟩
    cases indices with
    | nil => simp [replayFrom] at reached
    | cons i is =>
      let A := C.send j past c
      have ok : i < A.outcomes := by
        by_contra h
        simp [replayFrom, A, h] at reached
      cases report_eq : A.report ⟨i,ok⟩ with
      | none => simp [replayFrom, A, ok, report_eq] at reached
      | some out =>
        rcases out with ⟨sent,control'⟩
        have sent_eq : sent = word := by
          by_contra bad
          simp [replayFrom, A, ok, report_eq, bad] at reached
        have suffix : replayFrom C (j+1) (past ++ [(word,answer)]) control'
            (A.posterior ρ ⟨i,ok⟩) t is = some (next,σ) := by
          simpa only [replayFrom, ← show C.send j past c = A from rfl, A, dite_eq_left ok, report_eq,
            sent_eq, ite_true] using reached
        have combined := ih (j+1) (past ++ [(word,answer)]) control' (A.posterior ρ ⟨i,ok⟩) is suffix
        simpa only [List.cons_append, replayFrom, A, dite_eq_left ok, report_eq, sent_eq, ite_true,
          List.length_cons, Nat.add_assoc, Nat.add_comm 1 t.length, List.append_assoc,
          List.singleton_append, List.nil_append] using combined

/-- A surviving path's transcript and outcome indices uniquely recover
its sender control and posterior. The proof uses the actual reported Kraus
outcome at every transition and does not supply the receiver tape to replay. -/
theorem replay_reached {j : ℕ} {p : Position (log C) P n} (reach : Reached (log C) P n live j p) :
    replay C p.transcript p.control.2 = some (p.control.1,p.state) := by
  induction reach with
  | start => rfl
  | @next j p q before i _ transition ih =>
    let A := C.send j p.transcript p.control.1
    let a : Fin A.outcomes := i
    have report_eq : report (log C) P n p j i =
        (A.report a).map fun (m,c) => (m,(c,p.control.2 ++ [a.val]),A.posterior p.state a) :=
      report_log C P n p j i
    rw [report_eq] at transition
    cases seen : A.report a with
    | none =>
      rw [seen] at transition
      cases transition
    | some out =>
      rcases out with ⟨word,next⟩
      rw [seen] at transition
      let packet := (word,P.reply n p.tape p.transcript word)
      have valid : live (p.transcript ++ [packet]) = true := by
        by_contra dropped
        simp [reply,exchange,packet,dropped] at transition
      have eq : (⟨p.tape,p.transcript ++ [packet],(next,p.control.2 ++ [a.val]), A.posterior p.state a⟩ :
          Position (log C) P n) = q := by
        exact Option.some.inj (by simpa [reply,exchange,packet,valid] using transition)
      subst q
      change replayFrom C 0 [] C.control C.initial (p.transcript ++ [packet]) (p.control.2 ++ [a.val]) =
        some (next,A.posterior p.state a)
      rw [replayFrom_append C 0 [] C.control C.initial p.transcript [packet] p.control.2 [a.val]
        p.control.1 p.state ih]
      have length := Reached.length (log C) P n live before
      simp only [Nat.zero_add, List.nil_append, length]
      have inside : a.val < (C.send j p.transcript p.control.1).outcomes := a.isLt
      simp [packet, replayFrom, A, inside, seen]

theorem replay_of_support (j : ℕ) (p : Position (log C) P n)
    (supported : some p ∈ ((process (log C) P n live).run j).support) :
    replay C p.transcript p.control.2 = some (p.control.1,p.state) :=
  replay_reached C P n live ((reached_iff_support (log C) P n live j p).mpr supported)

end
end OwfCommit.NPOutcomeHistory
