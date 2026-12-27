import OwfCommit.Trees.NativeSubtreeHiding
import OwfCommit.Trees.ExchangeCost

/-! Public visits and native wire support for independently owned subtrees. -/
namespace OwfCommit.SubtreeWire

open ClassicalInteraction NativeHonestTree NativeSubtreeHiding InteractiveHashing
open scoped Classical
noncomputable section

variable {I : Type} (owner : ℕ → I)

/-- The native job order assigns one subtree tag to every exchange. -/
def visits (jobs : List Job) : List I :=
  visitSchedule (jobs.map fun j => (owner j.id,j.spec))

@[simp] theorem visits_cons (j : Job) (jobs : List Job) :
    visits owner (j::jobs) = List.replicate j.spec.rounds (owner j.id) ++ visits owner jobs := rfl

@[simp] theorem visits_length (jobs : List Job) : (visits owner jobs).length = rounds jobs := by
  induction jobs with
  | nil => rfl
  | cons j jobs ih => simp [visits_cons, rounds, ih]

/-- The scheduler and the native interpreter use the same next subtree. -/
theorem visits_at (jobs : List Job) (pos : ℕ) :
    (visits owner jobs)[pos]? = activeOwner owner jobs pos := by
  induction jobs generalizing pos with
  | nil => rfl
  | cons j jobs ih =>
    rw [visits_cons]
    by_cases current : pos < j.spec.rounds
    · rw [List.getElem?_append_left (by simpa using current)]
      simp [current, activeOwner]
    · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt current)]
      simpa [activeOwner, current] using ih (pos-j.spec.rounds)

variable [DecidableEq I]

/-- Project the part of a public exchange sequence belonging to one child. -/
def history (i : I) : List I → Transcript → Transcript
  | j::todo, packet::wire =>
    if j = i then packet :: history i todo wire else history i todo wire
  | _, _ => []

@[simp] theorem history_nil (i : I) (todo : List I) : history i todo [] = [] := by
  cases todo <;> rfl

private theorem history_repeat (i j : I) (r : ℕ) (todo : List I) (wire : Transcript) :
    history i (List.replicate r j ++ todo) wire =
      if j = i then wire.take r ++ history i todo (wire.drop r) else history i todo (wire.drop r) := by
  induction r generalizing wire with
  | zero => by_cases same : j = i <;> simp [same]
  | succ r ih =>
    cases wire with
    | nil => by_cases same : j = i <;> cases todo <;> simp [history, same]
    | cons packet wire =>
      simp only [List.replicate_succ, List.cons_append, history]
      rw [ih]
      by_cases same : j = i <;> simp [same]

/-- Grouping the observed exchanges by their visit tags gives exactly the
blockwise projection of `NativeHonestTree.run`, also for partial prefixes. -/
theorem history_visits (i : I) (jobs : List Job) (wire : Transcript) :
    history i (visits owner jobs) wire = wireProjection owner i jobs wire := by
  induction jobs generalizing wire with
  | nil => cases wire <;> rfl
  | cons j jobs ih => simp [visits_cons, history_repeat, wireProjection, ih]

/-- The next exchange updates the active child's history, leaving the
histories of other children unchanged. -/
theorem history_snoc (todo : List I) (i : I) (p : Transcript) (packet : Message × Message)
    (j : I) (next : todo[p.length]? = some j) :
    history i todo (p ++ [packet]) = if j = i then history i todo p ++ [packet] else history i todo p := by
  induction todo generalizing p with
  | nil => simp at next
  | cons head todo ih =>
    cases p with
    | nil =>
      have same : head = j := by simpa using next
      subst head
      by_cases h : j = i <;> cases todo <;> simp [history, h]
    | cons a p =>
      have rest : todo[p.length]? = some j := by simpa using next
      by_cases h : head = i <;> by_cases eq : j = i <;> simp [history, h, eq, ih p rest]

omit [DecidableEq I] in
theorem authentic_length {jobs : List Job} {done final : List Done} {wire : Transcript}
    (a : Authentic jobs done wire final) : wire.length = rounds jobs := by
  induction a with
  | empty => rfl
  | next input tr rd h a ih => simp [rounds, exchanges_length, NodeSpec.rounds, ih]

/-- If the wire uses the complete schedule, the projected runs contain
enough information to reconstruct the global completion. -/
theorem complete_of_projected (jobs : List Job) (done : List Done) (wire : Transcript)
    (length : wire.length = rounds jobs) (closed : ∀ j ∈ jobs, localInput owner j)
    (complete : ∀ i, ∃ out, NativeHonestTree.run (localJobs owner i jobs) (localDone owner i done)
      (wireProjection owner i jobs wire) = .complete out) :
    ∃ out, NativeHonestTree.run jobs done wire = .complete out := by
  induction jobs generalizing done wire with
  | nil =>
    have empty : wire = [] := List.length_eq_zero_iff.mp (by simpa [rounds] using length)
    subst wire
    exact ⟨done,rfl⟩
  | cons j tail ih =>
    let head := wire.take j.spec.rounds
    let rest := wire.drop j.spec.rounds
    have full : wire.length = j.spec.rounds + rounds tail := by simpa [rounds] using length
    have headLen : head.length = j.spec.rounds := List.length_take_of_le (by omega)
    have restLen : rest.length = rounds tail := by
      unfold rest
      rw [List.length_drop, full]
      omega
    have headClosed := closed j (List.mem_cons_self ..)
    obtain ⟨localOut,localComplete⟩ := complete (owner j.id)
    have localJobs_eq : localJobs owner (owner j.id) (j::tail) = j :: localJobs owner (owner j.id) tail := by
      simp [localJobs]
    have localH_eq : wireProjection owner (owner j.id) (j::tail) wire =
        head ++ wireProjection owner (owner j.id) tail rest := by
      simp [wireProjection, head, rest]
    rw [localJobs_eq, localH_eq] at localComplete
    have takeLocal : (head ++ wireProjection owner (owner j.id) tail rest).take j.spec.rounds = head := by
      rw [← headLen, List.take_left]
    have dropLocal : (head ++ wireProjection owner (owner j.id) tail rest).drop j.spec.rounds =
        wireProjection owner (owner j.id) tail rest := by
      rw [← headLen, List.drop_left]
    have readSame := input_projection owner j headClosed done
    rw [NativeHonestTree.run, readSame] at localComplete
    cases read : (j.input.read done).bind (decodeBits j.spec.inputWidth) with
    | none => simp [read] at localComplete
    | some input =>
      simp only [read, takeLocal] at localComplete
      cases step : j.spec.localRun input j.seed head with
      | abort => simp [step] at localComplete
      | send msg => simp [step] at localComplete
      | complete tr =>
        let record : Done := ⟨j.id,j.spec.record input j.seed tr⟩
        have stepLocal : NativeHonestTree.run (localJobs owner (owner j.id) tail)
            (localDone owner (owner j.id) done ++ [record])
            (wireProjection owner (owner j.id) tail rest) = .complete localOut := by
          simpa only [step, dropLocal, record] using localComplete
        have tailComplete (i : I) : ∃ out, NativeHonestTree.run (localJobs owner i tail)
            (localDone owner i (done ++ [record])) (wireProjection owner i tail rest) = .complete out := by
          by_cases who : owner j.id = i
          · subst i
            exact ⟨localOut, by simpa [localDone, record] using stepLocal⟩
          · obtain ⟨out,h⟩ := complete i
            exact ⟨out, by simpa [localJobs, localDone, wireProjection, who, record, rest] using h⟩
        obtain ⟨out,good⟩ := ih (done ++ [record]) rest restLen
          (fun q h => closed q (List.mem_cons_of_mem _ h)) tailComplete
        exact ⟨out, by simpa only [NativeHonestTree.run, read, step, head, rest, record] using good⟩

/-- On a full serialized wire, a native run completes exactly when all the
scheduled subtree histories complete on their own tapes. -/
theorem complete_iff_histories (jobs : List Job) (done : List Done) (wire : Transcript)
    (length : wire.length = (visits owner jobs).length) (closed : ∀ j ∈ jobs, localInput owner j) :
    (∃ out, NativeHonestTree.run jobs done wire = .complete out) ↔
      ∀ i, ∃ out, NativeHonestTree.run (localJobs owner i jobs) (localDone owner i done)
        (history i (visits owner jobs) wire) = .complete out := by
  simp only [history_visits]
  exact ⟨fun ⟨out,h⟩ i => ⟨localDone owner i out, project_complete owner h closed i⟩,
    complete_of_projected owner jobs done wire (by simpa using length) closed⟩

omit [DecidableEq I] in
/-- Each proper prefix of an authentic completed native trace emits the
sender word recorded at that position, for arbitrary adaptive replies. -/
theorem authentic_prefix {jobs : List Job} {done final : List Done} {wire : Transcript}
    (path : Authentic jobs done wire final) (pos : ℕ) (inRange : pos < wire.length) :
    NativeHonestTree.run jobs done (wire.take pos) = .send (wire[pos].1) := by
  induction path generalizing pos with
  | empty => simp at inRange
  | @next j jobs done tail final input t read complete next ih =>
    have blockLen : (exchanges 0 t).length = j.spec.rounds := exchanges_length 0 t
    by_cases within : pos < (exchanges 0 t).length
    · have own : ((exchanges 0 t).take pos).take j.spec.rounds = (exchanges 0 t).take pos := by
        apply List.take_of_length_le
        rw [List.length_take, ← blockLen]
        exact min_le_right _ _
      have honest := (complete_exchange 0 (j.spec.label input j.seed) (exchanges 0 t) t complete).2
      have localStep : j.spec.localRun input j.seed ((exchanges 0 t).take pos) =
          .send ((exchanges 0 t)[pos].1) := by
        have h : pos < (exchanges 0 (honestTranscript (challenges t) (j.spec.label input j.seed))).length := by
          rwa [honest]
        simpa only [NodeSpec.localRun, honest] using process_honest_prefix 0 (challenges t) (j.spec.label input j.seed) pos h
      simp only [List.take_append_of_le_length within.le, NativeHonestTree.run, read, own, localStep]
      rw [List.getElem_append_left within]
    · have after : (exchanges 0 t).length ≤ pos := Nat.le_of_not_gt within
      have htail : pos - (exchanges 0 t).length < tail.length := by
        rw [List.length_append] at inRange
        omega
      simp only [List.take_append, List.take_of_length_le after]
      rw [run_completed_job j jobs done _ input t read complete, ih _ htail]
      congr 2
      exact (List.getElem_append_right after).symm

theorem history_prefix (todo : List I) (i : I) {p wire : Transcript} (pref : p <+: wire) :
    history i todo p <+: history i todo wire := by
  induction todo generalizing p wire with
  | nil => simp [history]
  | cons j todo ih =>
    obtain ⟨tail,rfl⟩ := pref
    cases p with
    | nil => cases todo <;> simp [history]
    | cons packet p =>
      obtain ⟨right,historyEq⟩ := ih (p := p) (wire := p ++ tail) ⟨tail,rfl⟩
      by_cases same : j = i <;> exact ⟨right, by simp [history, same, ← historyEq]⟩

private theorem forall₂_at {A B : Type} {R : A → B → Prop} {left : List A} {right : List B}
    (all : List.Forall₂ R left right) (i : ℕ) {b : B} (get : right[i]? = some b) :
    ∃ a, left[i]? = some a ∧ R a b := by
  induction all generalizing i with
  | nil => simp at get
  | @cons a b' left right h rest ih =>
    cases i with
    | zero =>
      have same : b' = b := by simpa using get
      subst b'
      exact ⟨a,rfl,h⟩
    | succ i => exact ih i (by simpa using get)

variable {X Y : Type} {bound : ℕ}

/-- The local native interpreters and finite wire grammar for a given
serialized child job layout. -/
def jobWires (jobs : List Job) (childJobs : I → X → List Job)
    (readout : I → List Done → Y) (failure : Y) : I → LocalWire X Y (WireWord bound) :=
  fun i => LocalWire.ofJobs (childJobs i) ((localJobs owner i jobs).map Job.spec)
    WireWord.wire (WireWord.encode bound) (readout i) failure

/-- The actual visit's local sender and slot grammar agree with an authentic
wire at every position. The local lookup only reads that subtree's private tape. -/
theorem jobWires_step {jobs : List Job} {wire : Transcript} {final : List Done}
    (path : Authentic jobs [] wire final) (closed : ∀ j ∈ jobs, localInput owner j)
    (childJobs : I → X → List Job) (x : I → X) (tapes : ∀ i, childJobs i (x i) = localJobs owner i jobs)
    (readout : I → List Done → Y) (failure : Y) (room : 1 ≤ bound)
    (pos : ℕ) (inRange : pos < wire.length) (i : I) (visit : (visits owner jobs)[pos]? = some i)
    (fits : wire[pos].2.length ≤ bound) :
    let L := jobWires (bound := bound) owner jobs childJobs readout failure
    let h := history i (visits owner jobs) (wire.take pos)
    let a := (L i).send h (x i)
    WireWord.wire a = wire[pos].1 ∧ (L i).allowed h a (WireWord.encode bound wire[pos].2) = true := by
  dsimp only
  let h := history i (visits owner jobs) (wire.take pos)
  have sent := authentic_prefix path pos inRange
  obtain ⟨j,who,projected⟩ := project_send owner jobs [] (wire.take pos) wire[pos].1 closed sent
  have size : (wire.take pos).length = pos := List.length_take_of_le inRange.le
  rw [size, ← visits_at] at who
  rw [visit, Option.some.injEq] at who
  subst j
  rw [← history_visits] at projected
  have localSend : NativeHonestTree.send (childJobs i (x i)) h = wire[pos].1 := by
    rw [NativeHonestTree.send, tapes i]
    exact congrArg PhaseResult.message projected
  have sendWire : WireWord.wire ((jobWires (bound := bound) owner jobs childJobs readout failure i).send h (x i)) =
      wire[pos].1 := by
    have decode := LocalWire.ofJobs_bounded_message (childJobs i) ((localJobs owner i jobs).map Job.spec)
      room (readout i) failure (x i) h
    exact decode.trans localSend
  refine ⟨sendWire, ?_⟩
  have prev : (visits owner jobs)[(wire.take pos).length]? = some i := by rwa [size]
  have advance : history i (visits owner jobs) (wire.take (pos+1)) = h ++ [wire[pos]] := by
    rw [List.take_succ_eq_append_getElem inRange, history_snoc (visits owner jobs) i _ _ i prev]
    simp [h]
  have localPath := project_authentic owner path closed i
  have localSlots := authentic_slots localPath
  rw [← history_visits] at localSlots
  obtain ⟨tail,tailEq⟩ := history_prefix (visits owner jobs) i
    (p := wire.take (pos+1)) (wire := wire) (List.take_prefix _ _)
  have packetAt : (history i (visits owner jobs) wire)[h.length]? = some wire[pos] := by
    rw [← tailEq, advance, List.append_assoc, List.getElem?_append_right le_rfl]
    simp
  obtain ⟨slot,index,allows⟩ := forall₂_at localSlots h.length packetAt
  change jobAllows _ h _ _ = true
  rw [sendWire, WireWord.wire_encode _ fits]
  simpa only [jobAllows, index, Option.elim] using allows

/-- On completion, each scheduled output is read from the actual projected
native records. -/
theorem jobWires_done {jobs : List Job} {wire : Transcript} {final : List Done}
    (path : Authentic jobs [] wire final) (closed : ∀ j ∈ jobs, localInput owner j)
    (childJobs : I → X → List Job) (x : I → X) (tapes : ∀ i, childJobs i (x i) = localJobs owner i jobs)
    (readout : I → List Done → Y) (failure : Y) (i : I) :
    (jobWires (bound := bound) owner jobs childJobs readout failure i).output
      (history i (visits owner jobs) wire) (x i) = readout i (localDone owner i final) := by
  apply LocalWire.ofJobs_output
  rw [completion, tapes i, history_visits]
  have h := authentic_iff_complete.mp (project_authentic owner path closed i)
  simp only [localDone, List.filter_nil] at h
  rw [h]
  rfl

private def advance (h : I → Transcript) (i : I) (a b : WireWord bound) : I → Transcript :=
  Function.update h i (h i ++ [(WireWord.wire a,WireWord.wire b)])

/-- An exact wire for fixed tapes, retaining the actual scheduled output. -/
inductive Supported (L : I → LocalWire X Y (WireWord bound)) (x : I → X) :
    List I → (I → Transcript) → Transcript → (I → Y) → Prop
  | done (h : I → Transcript) : Supported L x [] h [] (fun i => (L i).output (h i) (x i))
  | step {i todo h wire out} (reply : WireWord bound)
      (accept : (L i).allowed (h i) ((L i).send (h i) (x i)) reply = true)
      (tail : Supported L x todo (advance h i ((L i).send (h i) (x i)) reply) wire out) :
      Supported L x (i::todo) h ((WireWord.wire ((L i).send (h i) (x i)), WireWord.wire reply)::wire) out

omit [DecidableEq I] in
private theorem packet_width {jobs : List Job} {done final : List Done} {wire : Transcript}
    (path : Authentic jobs done wire final) (budget : ∀ j ∈ jobs, 7*j.spec.inputWidth ≤ bound)
    (p : Message × Message) (mem : p ∈ wire) : p.2.length ≤ bound := by
  induction path with
  | empty => simp at mem
  | @next j jobs done tail final input t read complete rest ih =>
    rcases List.mem_append.mp mem with head | next
    · have fits := (ExchangeCost.completed_node_packet_width complete p head).2
      have width := budget j (List.mem_cons_self ..)
      have out := j.spec.outputFit
      unfold NodeSpec.challenges at fits
      omega
    · exact ih (fun k h => budget k (List.mem_cons_of_mem _ h)) next

/-- Replaying an authentic native wire on the visit schedule uses only
the matching subtree tape at each exchange and reaches its projected outputs. -/
theorem jobWires_supported {jobs : List Job} {wire : Transcript} {final : List Done}
    (path : Authentic jobs [] wire final) (closed : ∀ j ∈ jobs, localInput owner j)
    (childJobs : I → X → List Job) (x : I → X) (tapes : ∀ i, childJobs i (x i) = localJobs owner i jobs)
    (readout : I → List Done → Y) (failure : Y) (room : 1 ≤ bound)
    (budget : ∀ j ∈ jobs, 7*j.spec.inputWidth ≤ bound) :
    Supported (jobWires (bound := bound) owner jobs childJobs readout failure) x
      (visits owner jobs) (fun _ => []) wire (fun i => readout i (localDone owner i final)) := by
  let todo := visits owner jobs
  let L := jobWires (bound := bound) owner jobs childJobs readout failure
  let outputs := fun i => readout i (localDone owner i final)
  have length : todo.length = wire.length := (visits_length owner jobs).trans (authentic_length path).symm
  have reconstruct (remaining pre : Transcript) (split : pre ++ remaining = wire) :
      Supported L x (todo.drop pre.length) (fun i => history i todo pre) remaining outputs := by
    induction remaining generalizing pre with
    | nil =>
      have all : pre = wire := by simpa using split
      subst pre
      rw [List.drop_of_length_le length.le]
      have outputs_eq : (fun i => (L i).output (history i todo wire) (x i)) = outputs := by
        funext i
        exact jobWires_done owner path closed childJobs x tapes readout failure i
      rw [← outputs_eq]
      exact .done _
    | cons packet rest ih =>
      have posOK : pre.length < wire.length := by rw [← split, List.length_append]; simp
      have todoOK : pre.length < todo.length := by rwa [length]
      let i := todo[pre.length]
      have visit : todo[pre.length]? = some i := List.getElem?_eq_getElem todoOK
      have senderWindow : wire.take pre.length = pre := by rw [← split, List.take_left]
      have packetEq : wire[pre.length] = packet := by
        have eq : (pre ++ packet :: rest)[pre.length] = packet := by
          rw [List.getElem_append_right le_rfl]
          simp
        simpa only [split] using eq
      have fits : wire[pre.length].2.length ≤ bound := packet_width path budget _ (List.getElem_mem _)
      have step := jobWires_step owner path closed childJobs x tapes readout failure room pre.length
        posOK i visit fits
      dsimp only at step
      rw [senderWindow] at step
      let a := (L i).send (history i todo pre) (x i)
      let b := WireWord.encode bound packet.2
      have encoded : (WireWord.wire a,WireWord.wire b) = packet := by
        apply Prod.ext
        · exact step.1.trans (congrArg Prod.fst packetEq)
        · apply WireWord.wire_encode
          simpa only [packetEq] using fits
      have allows : (L i).allowed (history i todo pre) a b = true := by
        simpa only [packetEq] using step.2
      have moved : advance (fun j => history j todo pre) i a b = fun j => history j todo (pre ++ [packet]) := by
        funext j
        rw [history_snoc todo j pre packet i visit]
        by_cases same : i = j
        · subst j
          simp [advance, encoded]
        · simp [advance, Function.update_of_ne (Ne.symm same), same]
      have len : (pre ++ [packet]).length = pre.length+1 := by simp
      have pushed := ih (pre ++ [packet]) (by simpa [List.append_assoc] using split)
      rw [len, ← moved] at pushed
      rw [List.drop_eq_getElem_cons todoOK, ← encoded]
      exact .step b allows pushed
  simpa only [List.length_nil, List.drop_zero, history_nil] using reconstruct wire [] (by simp)

section Replay

variable {messages : Finset Message} (Q : ReplyPolicy messages)

private theorem replay_outside (L : I → LocalWire X Y (WireWord bound)) (x : I → X)
    (f : Transcript → (I → Y) → ℝ) (todo : List I) (h : I → Transcript) (start : Transcript)
    (zero : ∀ tail z, f (start ++ tail) z = 0) :
    LocalWire.replay L (ReplyTable.ofPolicy Q WireWord.wire) x f todo h start = 0 := by
  induction todo generalizing h start with
  | nil => simpa only [LocalWire.replay, List.append_nil] using zero [] (fun i => (L i).output (h i) (x i))
  | cons i todo ih =>
    unfold LocalWire.replay
    apply Finset.sum_eq_zero
    intro b _
    split
    next =>
      rw [ih]
      · exact mul_zero _
      · intro tail z
        simpa only [ReplyTable.advance, ReplyTable.ofPolicy, List.append_assoc] using
          zero ([(WireWord.wire ((L i).send (h i) (x i)),WireWord.wire b)] ++ tail) z
    next => rfl

/-- The exact completed wire has its original receiver probability. All
other branches vanish under the indicator for that full public wire. -/
theorem supported_replay {L : I → LocalWire X Y (WireWord bound)} {x : I → X}
    {todo : List I} {h : I → Transcript} {wire : Transcript} {out : I → Y}
    (trace : Supported L x todo h wire out) (pre : Transcript) (f : (I → Y) → ℝ) :
    LocalWire.replay L (ReplyTable.ofPolicy Q WireWord.wire) x
      (fun seen z => if seen = pre ++ wire then f z else 0) todo h pre = wireMass Q pre wire * f out := by
  induction trace generalizing pre with
  | done h => simp [LocalWire.replay, wireMass]
  | @step i todo h wire out b ok trace ih =>
    unfold LocalWire.replay
    rw [Finset.sum_eq_single b]
    · rw [ite_eq_left ok]
      have target : pre ++ (WireWord.wire ((L i).send (h i) (x i)), WireWord.wire b) :: wire =
          (pre ++ [(WireWord.wire ((L i).send (h i) (x i)), WireWord.wire b)]) ++ wire := by
        simp [List.append_assoc]
      rw [target]
      let a := (L i).send (h i) (x i)
      let start := pre ++ [(WireWord.wire a,WireWord.wire b)]
      change replyMass Q pre (WireWord.wire a) (WireWord.wire b) *
        LocalWire.replay L (ReplyTable.ofPolicy Q WireWord.wire) x
          (fun seen z => if seen = start ++ wire then f z else 0) todo (advance h i a b) start = _
      rw [ih]
      exact (mul_assoc _ _ _).symm
    · intro c _ other
      split
      next =>
        rw [replay_outside Q]
        · exact mul_zero _
        · intro tail z
          apply ite_eq_right
          intro equality
          have same := List.append_cancel_left (by
            simpa only [ReplyTable.advance, List.append_assoc, List.singleton_append] using equality)
          have replySame := congrArg Prod.snd (List.cons.inj same).1
          exact other (WireWord.wire.injective replySame)
      next => rfl
    · simp

/-- Direct original-weight replay of a completed authentic native wire,
with the exact projected private output at every child. -/
theorem assembled_native_wire {jobs : List Job} {wire : Transcript} {final : List Done}
    (path : Authentic jobs [] wire final) (closed : ∀ j ∈ jobs, localInput owner j)
    (childJobs : I → X → List Job) (x : I → X) (tapes : ∀ i, childJobs i (x i) = localJobs owner i jobs)
    (readout : I → List Done → Y) (failure : Y) (room : 1 ≤ bound)
    (budget : ∀ j ∈ jobs, 7*j.spec.inputWidth ≤ bound) (pre : Transcript) (f : (I → Y) → ℝ) :
    let L := jobWires (bound := bound) owner jobs childJobs readout failure
    (LocalWire.assemble L WireWord.wire (visits owner jobs) (fun _ => [])).replay
      (ReplyTable.ofPolicy Q WireWord.wire) x (fun seen z => if seen = pre ++ wire then f z else 0) pre =
      wireMass Q pre wire * f (fun i => readout i (localDone owner i final)) := by
  dsimp only
  let L := jobWires (bound := bound) owner jobs childJobs readout failure
  let f' := fun seen z => if seen = pre ++ wire then f z else 0
  exact (LocalWire.assemble_replay L (ReplyTable.ofPolicy Q WireWord.wire) x f' (visits owner jobs) (fun _ => []) pre).trans
    (supported_replay Q (jobWires_supported owner path closed childJobs x tapes readout failure room budget) pre f)

end Replay

end
end OwfCommit.SubtreeWire
