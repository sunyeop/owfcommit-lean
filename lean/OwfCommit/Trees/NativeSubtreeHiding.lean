import OwfCommit.Trees.NativeNodeHiding

/-! Compile a finite schedule of actual classical exchanges into the
interleaved protocol, keeping its complete public wire view. -/
namespace OwfCommit.NativeSubtreeHiding

open ClassicalInteraction InterleavedHiding NativeHonestTree
open scoped Classical
noncomputable section

variable {I X Y M : Type} [DecidableEq I] [Fintype I] [Fintype X] [Fintype Y] [Fintype M]

/-- A finite public-prefix tree. Each exchange sends the indicated honest
local message before querying the receiver on that exact public prefix.
Malformed replies select an aborted continuation in the tree. -/
inductive Scheduled : (I → Protocol X Y M) → Type
  | abort (s : I → Protocol X Y M) : Scheduled s
  | done (out : I → X → Y) : Scheduled (fun i => .done (out i))
  | exchange (s : I → Protocol X Y M) (i : I) (msg : X → M)
      (nextLocal : M → M → Protocol X Y M)
      (legal : s i = .send msg (fun a => .receive (nextLocal a)))
      (next : ∀ a b, Scheduled (Function.update s i (nextLocal a b))) : Scheduled s

structure ReplyTable (M : Type) [Fintype M] where
  wire : M → Message
  weight : Transcript → M → M → ℝ
  nonneg : ∀ t a b, 0 ≤ weight t a b
  total_le : ∀ t a, (∑ b, weight t a b) ≤ 1

def ReplyTable.advance (Q : ReplyTable M) (t : Transcript) (a b : M) : Transcript :=
  t ++ [(Q.wire a,Q.wire b)]

/-- Finite output alphabet may include sender symbols outside the receiver
alphabet, and the missing reply mass is the receiver's abort mass. -/
def ReplyTable.ofPolicy {messages : Finset Message} (Q : ReplyPolicy messages) (wire : M ↪ Message) : ReplyTable M where
  wire := wire
  weight t a b := replyMass Q t (wire a) (wire b)
  nonneg t a b := (replyMass_range Q t (wire a) (wire b)).1
  total_le t a := by
    let included : Finset M := Finset.univ.filter fun b => wire b ∈ messages
    let branch (b : M) : Option (↥messages) :=
      if h : wire b ∈ messages then some ⟨wire b,h⟩ else none
    have keep : (∑ b : M, replyMass Q t (wire a) (wire b)) =
        ∑ b ∈ included, Q.transition t (wire a) (branch b) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : wire b ∈ messages <;> simp [replyMass, branch, h]
    rw [keep, ← Q.total t (wire a)]
    apply Finset.sum_le_sum_of_injOn branch _ (Finset.subset_univ _) _ (fun b _ _ => Q.nonneg t (wire a) b)
    · intro b hb c hc h
      have hb' : wire b ∈ messages := (Finset.mem_filter.mp hb).2
      have hc' : wire c ∈ messages := (Finset.mem_filter.mp hc).2
      exact wire.injective (by simpa [branch, hb', hc'] using h)
    · intro b _
      rfl

/-- A finite wire alphabet retaining every word up to the given length.
The sender and receiver can use the same alphabet with exact decoding. -/
abbrev WireWord (bound : ℕ) := Σ length : Fin (bound+1), Bits length.val

def WireWord.wire {bound : ℕ} : WireWord bound ↪ Message where
  toFun w := List.ofFn w.2
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have same : i = j := Fin.ext (by simpa using congrArg List.length eq)
    subst j
    have bits : x = y := by
      simpa using congrArg (InteractiveHashing.decodeBits i.val) eq
    subst y
    rfl

def WireWord.encode (bound : ℕ) (w : Message) : WireWord bound :=
  if h : w.length ≤ bound then ⟨⟨w.length, Nat.lt_succ_of_le h⟩, w.get⟩ else ⟨0, Fin.elim0⟩

@[simp] theorem WireWord.wire_encode {bound : ℕ} (w : Message) (h : w.length ≤ bound) :
    WireWord.wire (WireWord.encode bound w) = w := by
  unfold WireWord.encode
  rw [dite_eq_left h]
  exact List.ofFn_get w

namespace Scheduled

variable {s s' : I → Protocol X Y M}

/-- The `Run` and the decoding of its public paths are built together,
so the exact emitted wires survive dependent protocol transitions. -/
structure Compiled (s : I → Protocol X Y M) where
  run : Run s
  view : run.Path → Transcript

def Compiled.test (C : Compiled s) (p : I → X → ℝ) (f : Transcript → (I → Y) → ℝ) : ℝ :=
  ∑ u : C.run.Path, ∑ y : I → Y, C.run.joint p u y * f (C.view u) y

private def Compiled.cast (h : s = s') (C : Compiled s) : Compiled s' := h ▸ C

@[simp] private theorem Compiled.test_cast (h : s = s') (C : Compiled s)
    (p : I → X → ℝ) (f : Transcript → (I → Y) → ℝ) : (C.cast h).test p f = C.test p f := by
  cases h
  rfl

omit [Fintype I] [Fintype X] [Fintype Y] in
@[simp] private theorem Compiled.valid_cast (h : s = s') (C : Compiled s) :
    (C.cast h).run.valid ↔ C.run.valid := by cases h; rfl

private def Compiled.receive (i : I) (localNext : M → Protocol X Y M)
    (legal : s i = .receive localNext) (q : M → ℝ) (hq : ∀ b, 0 ≤ q b)
    (next : ∀ b, Compiled (Function.update s i (localNext b))) : Compiled s where
  run := .receive s i localNext legal q hq (fun b => (next b).run)
  view u := (next u.1).view u.2

private def Compiled.send (i : I) (msg : X → M) (localNext : M → Protocol X Y M)
    (legal : s i = .send msg localNext)
    (next : ∀ a, Compiled (Function.update s i (localNext a))) : Compiled s where
  run := .send s i msg localNext legal (fun a => (next a).run)
  view u := (next u.1).view u.2

private theorem Compiled.test_receive (i : I) (localNext : M → Protocol X Y M)
    (legal : s i = .receive localNext) (q : M → ℝ) (hq : ∀ b, 0 ≤ q b)
    (next : ∀ b, Compiled (Function.update s i (localNext b)))
    (p : I → X → ℝ) (f : Transcript → (I → Y) → ℝ) :
    (Compiled.receive i localNext legal q hq next).test p f = ∑ b, q b * (next b).test p f := by
  change (∑ u : Σ b, (next b).run.Path, ∑ y, (q u.1 * (next u.1).run.joint p u.2 y) *
    f ((next u.1).view u.2) y) = _
  simp only [Fintype.sum_sigma, mul_assoc, ← Finset.mul_sum, Compiled.test]

private theorem Compiled.test_send (i : I) (msg : X → M) (localNext : M → Protocol X Y M)
    (legal : s i = .send msg localNext)
    (next : ∀ a, Compiled (Function.update s i (localNext a)))
    (p : I → X → ℝ) (f : Transcript → (I → Y) → ℝ) :
    (Compiled.send i msg localNext legal next).test p f =
      ∑ a, (next a).test (Function.update p i (restrict msg a (p i))) f := by
  change (∑ u : Σ a, (next a).run.Path, ∑ y, (next u.1).run.joint
    (Function.update p i (restrict msg u.1 (p i))) u.2 y * f ((next u.1).view u.2) y) = _
  simp only [Fintype.sum_sigma, Compiled.test]

omit [Fintype I] [Fintype X] [Fintype Y] [Fintype M] in
private theorem update_twice (s : I → Protocol X Y M) (i : I) (P Q : Protocol X Y M) :
    Function.update s i Q = Function.update (Function.update s i P) i Q := by
  funext j
  by_cases eq : j = i
  · subst j; simp
  · simp [Function.update_of_ne eq]

def compile (Q : ReplyTable M) : {s : I → Protocol X Y M} → Scheduled s → Transcript → Compiled s
  | _, .abort s, t => ⟨.abort s, fun _ => t⟩
  | _, .done out, t => ⟨.done out, fun _ => t⟩
  | _, .exchange s i msg nextLocal legal next, t =>
    Compiled.send i msg (fun a => .receive (nextLocal a)) legal (fun a =>
      Compiled.receive i (nextLocal a) (Function.update_self ..) (Q.weight t a) (Q.nonneg t a) (fun b =>
        (compile Q (next a b) (Q.advance t a b)).cast (update_twice s i _ _)))

omit [Fintype I] [Fintype X] [Fintype Y] in
theorem compile_valid (Q : ReplyTable M) (P : Scheduled s) (t : Transcript) :
    (P.compile Q t).run.valid := by
  induction P generalizing t with
  | abort => trivial
  | done => trivial
  | exchange s i msg nextLocal legal next ih =>
    change ∀ a, (∑ b, Q.weight t a b) ≤ 1 ∧ _
    exact fun a => ⟨Q.total_le t a, fun b => (Compiled.valid_cast ..).2 (ih a b _)⟩

/-- Execute the same exchanges directly on a fixed set of honest subtree
tapes. The honest send is computed from just the current subtree tape. -/
def replay (Q : ReplyTable M) (x : I → X) (f : Transcript → (I → Y) → ℝ) :
    {s : I → Protocol X Y M} → Scheduled s → Transcript → ℝ
  | _, .abort _, _ => 0
  | _, .done out, t => f t (fun i => out i (x i))
  | _, .exchange _ i msg _ _ next, t =>
    let a := msg (x i)
    ∑ b, Q.weight t a b * replay Q x f (next a b) (Q.advance t a b)

omit [Fintype X] [Fintype M] in
private theorem weight_restrict (p : I → X → ℝ) (i : I) (msg : X → M) (a : M) (x : I → X) :
    (∏ j, Function.update p i (restrict msg a (p i)) j (x j)) =
      if msg (x i) = a then ∏ j, p j (x j) else 0 := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  have h : (∏ j ∈ Finset.univ.erase i, Function.update p i (restrict msg a (p i)) j (x j)) =
      ∏ j ∈ Finset.univ.erase i, p j (x j) := by
    exact Finset.prod_congr rfl fun j hj => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h, ← Finset.mul_prod_erase _ (fun j => p j (x j)) (Finset.mem_univ i)]
  by_cases eq : msg (x i) = a <;> simp [restrict, eq]

private theorem terminal_test (p : I → X → ℝ) (out : I → X → Y) (F : (I → Y) → ℝ) :
    (∑ y, (∏ i, push (out i) (p i) (y i)) * F y) =
      ∑ x : I → X, (∏ i, p i (x i)) * F (fun i => out i (x i)) := by
  simp only [push, Fintype.prod_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (fun i => out i (x i))]
  · simp
  · intro y _ different
    obtain ⟨i, hi⟩ := Function.ne_iff.mp different
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Ne.symm hi]), zero_mul]
  · simp

/-- Exact replay on every test of the completed public transcript and
private output tuple. All source tape weights and receiver aborts are kept. -/
theorem compile_test (Q : ReplyTable M) (P : Scheduled s) (t : Transcript)
    (p : I → X → ℝ) (f : Transcript → (I → Y) → ℝ) :
    (P.compile Q t).test p f = ∑ x : I → X, (∏ i, p i (x i)) * P.replay Q x f t := by
  induction P generalizing t p with
  | abort => simp [compile, Compiled.test, Run.joint, replay]
  | done out =>
    change (∑ _ : Unit, ∑ y : I → Y, (∏ i, push (out i) (p i) (y i)) * f t y) =
      ∑ x : I → X, (∏ i, p i (x i)) * f t (fun i => out i (x i))
    rw [Fintype.sum_unique]
    exact terminal_test p out (f t)
  | exchange s i msg nextLocal legal next ih =>
    simp only [compile, Compiled.test_send, Compiled.test_receive, Compiled.test_cast, ih, weight_restrict]
    simp only [Finset.mul_sum]
    let atom (a b : M) (x : I → X) := Q.weight t a b *
      ((if msg (x i) = a then ∏ j, p j (x j) else 0) * replay Q x f (next a b) (Q.advance t a b))
    have reorder : (∑ a, ∑ b, ∑ x, atom a b x) = ∑ x, ∑ a, ∑ b, atom a b x := by
      calc
        _ = ∑ a, ∑ x, ∑ b, atom a b x := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    change (∑ a, ∑ b, ∑ x, atom a b x) = _
    rw [reorder]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_eq_single (msg (x i))]
    · simp only [atom, replay, ite_true, Finset.mul_sum, mul_left_comm]
    · intro a _ different
      simp [atom, Ne.symm different]
    · simp

end Scheduled

/-- Local public histories select the private sender action. The validity
test is public. A local job may use a hidden tape, while all global
receiver decisions are performed by the single reply policy. -/
structure LocalWire (X Y M : Type) where
  send : Transcript → X → M
  allowed : Transcript → M → M → Bool
  output : Transcript → X → Y

namespace LocalWire

def protocol (L : LocalWire X Y M) (wire : M → Message) : ℕ → Transcript → Protocol X Y M
  | 0, h => .done (L.output h)
  | n+1, h => .send (L.send h) (fun a => .receive fun b =>
      if L.allowed h a b then protocol L wire n (h ++ [(wire a, wire b)]) else .abort)

def profile (L : I → LocalWire X Y M) (wire : M → Message) (schedule : List I) (h : I → Transcript) :
    I → Protocol X Y M := fun i => (L i).protocol wire (schedule.count i) (h i)

private def advance (wire : M → Message) (h : I → Transcript) (i : I) (a b : M) : I → Transcript :=
  Function.update h i (h i ++ [(wire a,wire b)])

omit [Fintype I] [Fintype X] [Fintype Y] [Fintype M] in
private theorem update_profile (L : I → LocalWire X Y M) (wire : M → Message) (todo : List I)
    (h : I → Transcript) (i : I) (a b : M) :
    profile L wire todo (advance wire h i a b) = Function.update (profile L wire (i::todo) h) i
      ((L i).protocol wire (todo.count i) (h i ++ [(wire a,wire b)])) := by
  funext j
  by_cases same : j = i
  · subst j
    simp [profile, advance]
  · simp [profile, advance, same, Ne.symm same]

private def castPlan {s s' : I → Protocol X Y M} (h : s = s') (P : Scheduled s) : Scheduled s' := h ▸ P

omit [Fintype I] [Fintype X] [Fintype Y] in
@[simp] private theorem replay_castPlan {s s' : I → Protocol X Y M} (h : s = s') (P : Scheduled s)
    (Q : ReplyTable M) (x : I → X) (f : Transcript → (I → Y) → ℝ) (t : Transcript) :
    (castPlan h P).replay Q x f t = P.replay Q x f t := by cases h; rfl

/-- Compile the real list of scheduled subtree visits. Local histories
are updated only at their visited subtree, and malformed replies halt. -/
def assemble (L : I → LocalWire X Y M) (wire : M → Message) :
    (todo : List I) → (h : I → Transcript) → Scheduled (profile L wire todo h)
  | [], h => .done (fun i => (L i).output (h i))
  | i::todo, h =>
    let next a b := if (L i).allowed (h i) a b then
      (L i).protocol wire (todo.count i) (h i ++ [(wire a, wire b)]) else .abort
    .exchange (profile L wire (i::todo) h) i ((L i).send (h i)) next
      (by simp [profile, protocol, next]) (fun a b =>
        if legal : (L i).allowed (h i) a b then
          castPlan ((update_profile L wire todo h i a b).trans (by simp only [next, legal, ite_true]))
            (assemble L wire todo (advance wire h i a b))
        else .abort _)

/-- Read the sender tapes and the original receiver transitions directly
at the scheduled exchange, without going through an interleaved path. -/
def replay (L : I → LocalWire X Y M) (Q : ReplyTable M) (x : I → X)
    (score : Transcript → (I → Y) → ℝ) : List I → (I → Transcript) → Transcript → ℝ
  | [], h, t => score t (fun i => (L i).output (h i) (x i))
  | i::todo, h, t =>
    let a := (L i).send (h i) (x i)
    ∑ b, if (L i).allowed (h i) a b then
      Q.weight t a b * replay L Q x score todo (advance Q.wire h i a b) (Q.advance t a b) else 0

omit [Fintype I] [Fintype X] [Fintype Y] in
theorem assemble_replay (L : I → LocalWire X Y M) (Q : ReplyTable M) (x : I → X)
    (score : Transcript → (I → Y) → ℝ) (todo : List I) (h : I → Transcript) (t : Transcript) :
    (assemble L Q.wire todo h).replay Q x score t = replay L Q x score todo h t := by
  induction todo generalizing h t with
  | nil => rfl
  | cons i todo ih =>
    simp only [assemble, Scheduled.replay, replay]
    apply Finset.sum_congr rfl
    intro b _
    by_cases legal : (L i).allowed (h i) ((L i).send (h i) (x i)) b <;>
      simp [legal, ih, Scheduled.replay]

/-- Original serialized scoring law for every public-wire/output test.
The associated `compile_valid` proves the adaptive interleaving is legal. -/
theorem compiled_replay (L : I → LocalWire X Y M) (Q : ReplyTable M)
    (todo : List I) (h : I → Transcript) (t : Transcript)
    (p : I → X → ℝ) (score : Transcript → (I → Y) → ℝ) :
    ((assemble L Q.wire todo h).compile Q t).test p score =
      ∑ x : I → X, (∏ i, p i (x i)) * replay L Q x score todo h t := by
  simp only [Scheduled.compile_test, assemble_replay]

end LocalWire

/-- The native wire alternates a blank prompt with a checked triangular row,
and a one-bit answer with a blank acknowledgment. -/
inductive Slot where
  | row (width position : ℕ)
  | acknowledgment

def Slot.allows : Slot → Message → Message → Bool
  | .row width position, sent, reply => decide (sent = []) && (InteractiveHashing.decodeRow width position reply).isSome
  | .acknowledgment, sent, reply => decide (sent.length = 1 ∧ reply = [])

def nodeSlots : (m k position : ℕ) → List Slot
  | 0, _, _ => []
  | m+1, k, position => .row (k+m) position :: .acknowledgment :: nodeSlots m k (position+1)

@[simp] theorem nodeSlots_length (m k position : ℕ) : (nodeSlots m k position).length = 2*m := by
  induction m generalizing position with
  | zero => rfl
  | succ m ih => simp only [nodeSlots, List.length_cons, ih]; omega

theorem nodeSlots_exchanges {m k : ℕ} (position : ℕ) (t : InteractiveHashing.PublicTranscript m k) :
    List.Forall₂ (fun (slot : Slot) (pair : Message × Message) => slot.allows pair.1 pair.2 = true)
      (nodeSlots m k position) (exchanges position t) := by
  induction m generalizing position with
  | zero => exact .nil
  | succ m ih =>
    change (Bits (k+m) × Bool) × InteractiveHashing.PublicTranscript m k at t
    obtain ⟨⟨row,bit⟩,t⟩ := t
    refine .cons ?_ (.cons ?_ (ih (position+1) t))
    · simp [Slot.allows, InteractiveHashing.decodeRow_encodeRow]
    · simp [Slot.allows]

private theorem process_send_bounds {m k position : ℕ} {label : Bits (k+m)} {w : Transcript} {msg : Message}
    (sending : process m k position label w = .send msg) : w.length < 2*m ∧ msg.length ≤ 1 := by
  induction m generalizing position w msg with
  | zero => cases w <;> simp [process] at sending
  | succ m ih =>
    rcases w with _ | ⟨⟨prompt,reply⟩,tail⟩
    · simp [process] at sending
      subst msg
      simp
    · cases prompt with
      | cons _ _ => simp [process] at sending
      | nil =>
        cases decoded : InteractiveHashing.decodeRow (k+m) position reply with
        | none => simp [process, decoded] at sending
        | some row =>
          rcases tail with _ | ⟨⟨answer,ack⟩,rest⟩
          · simp [process, decoded] at sending
            subst msg
            simp; omega
          · cases ack with
            | cons _ _ => cases answer with | nil => simp [process, decoded] at sending
                                            | cons bit tail => cases tail <;> simp [process, decoded] at sending
            | nil =>
              rcases answer with _ | ⟨bit, _ | ⟨b,extra⟩⟩
              · simp [process, decoded] at sending
              · by_cases good : bit = InteractiveHashing.innerProduct (InteractiveHashing.cons true row) label
                · cases next : process m k (position+1) (Fin.tail label) rest with
                  | complete _ => simp [process, decoded, good, next] at sending
                  | abort => simp [process, decoded, good, next] at sending
                  | send out =>
                    have short := ih next
                    have result : out = msg := by
                      simpa [process, decoded, good, next] using sending
                    subst msg
                    exact ⟨by simp only [List.length_cons]; omega,short.2⟩
                · simp [process, decoded, good] at sending
              · simp [process, decoded] at sending

def jobSlots (nodes : List NodeSpec) : List Slot :=
  nodes.flatMap fun N => nodeSlots N.challenges N.outputWidth 0

private theorem forall₂_append {A B : Type} {r : A → B → Prop} {a a' : List A} {b b' : List B}
    (first : List.Forall₂ r a b) (last : List.Forall₂ r a' b') : List.Forall₂ r (a ++ a') (b ++ b') := by
  induction first with
  | nil => exact last
  | cons h _ ih => exact .cons h ih

theorem authentic_slots {jobs : List Job} {done records : List Done} {t : Transcript}
    (h : Authentic jobs done t records) : List.Forall₂
      (fun (slot : Slot) (pair : Message × Message) => slot.allows pair.1 pair.2 = true)
      (jobSlots (jobs.map Job.spec)) t := by
  induction h with
  | empty => exact .nil
  | next input tr read complete rest ih =>
    exact forall₂_append (nodeSlots_exchanges 0 tr) ih

theorem authentic_iff_complete {jobs : List Job} {done records : List Done} {wire : Transcript} :
    Authentic jobs done wire records ↔ NativeHonestTree.run jobs done wire = .complete records := by
  constructor
  · intro trace
    induction trace with
    | empty => rfl
    | next input tr read complete rem ih =>
      rw [NativeHonestTree.run_completed_job _ _ _ _ _ _ read complete, ih]
  · intro completed
    induction jobs generalizing done wire with
    | nil =>
      cases wire with
      | nil =>
        have eq : done = records := by simpa [NativeHonestTree.run] using completed
        subst done
        exact .empty _
      | cons _ _ => simp [NativeHonestTree.run] at completed
    | cons j jobs ih =>
      cases input : (j.input.read done).bind (InteractiveHashing.decodeBits j.spec.inputWidth) with
      | none => simp [NativeHonestTree.run, input] at completed
      | some value =>
        cases localStep : j.spec.localRun value j.seed (wire.take j.spec.rounds) with
        | abort => simp [NativeHonestTree.run, input, localStep] at completed
        | send msg => simp [NativeHonestTree.run, input, localStep] at completed
        | complete tr =>
          have head := (complete_exchange 0 (j.spec.label value j.seed) (wire.take j.spec.rounds) tr localStep).1
          have tail := ih (done := done ++ [⟨j.id,j.spec.record value j.seed tr⟩]) (wire := wire.drop j.spec.rounds)
            (by simpa only [NativeHonestTree.run, input, localStep] using completed)
          have hc : j.spec.localRun value j.seed (exchanges 0 tr) = .complete tr := head ▸ localStep
          rw [← List.take_append_drop j.spec.rounds wire, head]
          exact .next value tr input hc tail

/-- Repeat a job's subtree tag once per wire exchange. The first phase
feeds this function its source-then-parent job order, and the second its
postorder jobs. No receiver move can change this serialized schedule. -/
def visitSchedule (jobs : List (I × NodeSpec)) : List I :=
  jobs.flatMap fun (i,N) => List.replicate N.rounds i

def jobAllows (nodes : List NodeSpec) (h : Transcript) (a b : Message) : Bool :=
  ((jobSlots nodes)[h.length]?).elim false (fun slot => slot.allows a b)

/-- The local send and completion reads are the actual native job
interpreter. A finite wire code is supplied for its bounded message alphabet. -/
def LocalWire.ofJobs (jobs : X → List Job) (nodes : List NodeSpec) (wire : M → Message)
    (code : Message → M) (readout : List Done → Y) (failure : Y) : LocalWire X Y M where
  send h x := code (NativeHonestTree.send (jobs x) h)
  allowed h a b := jobAllows nodes h (wire a) (wire b)
  output h x := (completion (jobs x) h).elim failure readout

omit [Fintype X] [Fintype Y] [Fintype M] in
theorem LocalWire.ofJobs_output {jobs : X → List Job} {nodes : List NodeSpec}
    {wire : M → Message} {code : Message → M} {readout : List Done → Y} {failure : Y}
    (x : X) (h : Transcript) (done : List Done) (actual : completion (jobs x) h = some done) :
    (LocalWire.ofJobs jobs nodes wire code readout failure).output h x = readout done := by
  simp [LocalWire.ofJobs, actual]

omit [Fintype X] [Fintype Y] [Fintype M] in
theorem LocalWire.ofJobs_message {jobs : X → List Job} {nodes : List NodeSpec}
    {wire : M → Message} {code : Message → M} {readout : List Done → Y} {failure : Y}
    (x : X) (h : Transcript)
    (encoded : wire (code (NativeHonestTree.send (jobs x) h)) = NativeHonestTree.send (jobs x) h) :
    wire ((LocalWire.ofJobs jobs nodes wire code readout failure).send h x) = NativeHonestTree.send (jobs x) h := encoded

theorem send_width (jobs : List Job) (h : Transcript) : (NativeHonestTree.send jobs h).length ≤ 1 := by
  suffices width : ∀ done, ((NativeHonestTree.run jobs done h).message).length ≤ 1 from width []
  induction jobs generalizing h with
  | nil => intro done; cases h <;> simp [NativeHonestTree.run, PhaseResult.message]
  | cons j jobs ih =>
    intro done
    unfold NativeHonestTree.run
    cases r : (j.input.read done).bind (InteractiveHashing.decodeBits j.spec.inputWidth) with
    | none => simp [PhaseResult.message]
    | some val =>
      cases step : j.spec.localRun val j.seed (h.take j.spec.rounds) with
      | abort => simp [step, PhaseResult.message]
      | send msg => simpa [step, PhaseResult.message] using (process_send_bounds step).2
      | complete t => simpa only [step] using ih (h.drop j.spec.rounds) (done ++ [⟨j.id,j.spec.record val j.seed t⟩])

omit [Fintype X] [Fintype Y] in
theorem LocalWire.ofJobs_bounded_message (jobs : X → List Job) (nodes : List NodeSpec)
    {bound : ℕ} (hbound : 1 ≤ bound) (readout : List Done → Y) (failure : Y) (x : X) (h : Transcript) :
    WireWord.wire ((LocalWire.ofJobs jobs nodes WireWord.wire (WireWord.encode bound) readout failure).send h x) =
      NativeHonestTree.send (jobs x) h := by
  exact WireWord.wire_encode _ ((send_width (jobs x) h).trans hbound)

section Projection

variable (owner : ℕ → I)

def localJobs (i : I) (jobs : List Job) : List Job := jobs.filter fun j => owner j.id = i

def localDone (i : I) (done : List Done) : List Done := done.filter fun d => owner d.id = i

def localInput (j : Job) : Prop :=
  match j.input with
  | .source _ => True
  | .children ids => ∀ id ∈ ids, owner id = owner j.id

omit [Fintype I] in
private theorem find_local (done : List Done) (i : I) (id : ℕ) (own : owner id = i) :
    (localDone owner i done).find? (fun d => d.id == id) = done.find? (fun d => d.id == id) := by
  induction done with
  | nil => rfl
  | cons d done ih =>
    have tail : (done.filter (fun d => owner d.id = i)).find? (fun d => d.id == id) =
        done.find? (fun d => d.id == id) := ih
    by_cases same : d.id = id
    · simp [localDone, same, own]
    · by_cases h : owner d.id = i <;> simp [localDone, same, h, tail]

omit [Fintype I] in
theorem input_projection (j : Job) (closed : localInput owner j) (done : List Done) :
    j.input.read (localDone owner (owner j.id) done) = j.input.read done := by
  cases eq : j.input with
  | source value => rfl
  | children ids =>
    have same : (ids.mapM fun id => (localDone owner (owner j.id) done).find? (fun d => d.id == id)) =
        ids.mapM (fun id => done.find? (fun d => d.id == id)) := by
      have own : ∀ id ∈ ids, owner id = owner j.id := by simpa only [localInput, eq] using closed
      clear closed eq
      induction ids with
      | nil => rfl
      | cons id ids ih =>
        rw [List.mapM_cons, List.mapM_cons, find_local owner done (owner j.id) id (own id (by simp)),
          ih (fun id' mem => own id' (by simp [mem]))]
    exact congrArg (fun found : Option (List Done) =>
      found.bind fun rows => some ((rows.map fun d => d.record.index).flatten)) same

/-- A serialized native prefix consists of checked, fully consumed blocks
and one active partial block. Its local histories are computed by projecting
these same blocks onto their public subtree tags. -/
inductive ActivePrefix : List Job → List Done → Transcript → (I → Transcript) → I → Message → Prop
  | active {j : Job} {jobs : List Job} {done : List Done} {part : Transcript} {msg : Message}
      (closed : localInput owner j) (input : Bits j.spec.inputWidth)
      (read : (j.input.read done).bind (InteractiveHashing.decodeBits j.spec.inputWidth) = some input)
      (short : part.length < j.spec.rounds) (sent : j.spec.localRun input j.seed part = .send msg) :
      ActivePrefix (j::jobs) done part (Function.update (fun _ => []) (owner j.id) part) (owner j.id) msg
  | previous {j : Job} {jobs : List Job} {done : List Done} {tail : Transcript}
      {h : I → Transcript} {i : I} {msg : Message} (closed : localInput owner j)
      (input : Bits j.spec.inputWidth) (t : InteractiveHashing.PublicTranscript j.spec.challenges j.spec.outputWidth)
      (read : (j.input.read done).bind (InteractiveHashing.decodeBits j.spec.inputWidth) = some input)
      (completed : j.spec.localRun input j.seed (exchanges 0 t) = .complete t)
      (rest : ActivePrefix jobs (done ++ [⟨j.id,j.spec.record input j.seed t⟩]) tail h i msg) :
      ActivePrefix (j::jobs) done (exchanges 0 t ++ tail)
        (Function.update h (owner j.id) (exchanges 0 t ++ h (owner j.id))) i msg

omit [Fintype I] in
theorem ActivePrefix.global_send {jobs : List Job} {done : List Done} {wire : Transcript}
    {h : I → Transcript} {i : I} {msg : Message} (p : ActivePrefix owner jobs done wire h i msg) :
    NativeHonestTree.run jobs done wire = .send msg := by
  induction p with
  | active closed input read short sent => simp [NativeHonestTree.run, read, List.take_of_length_le short.le, sent]
  | previous closed input t read completed rest ih => rw [NativeHonestTree.run_completed_job _ _ _ _ _ _ read completed, ih]

omit [Fintype I] in
theorem ActivePrefix.local_send {jobs : List Job} {done : List Done} {wire : Transcript}
    {h : I → Transcript} {i : I} {msg : Message} (p : ActivePrefix owner jobs done wire h i msg) :
    NativeHonestTree.run (localJobs owner i jobs) (localDone owner i done) (h i) = .send msg := by
  induction p with
  | @active j jobs done part msg closed input read short sent =>
    have readLocal : (j.input.read (localDone owner (owner j.id) done)).bind
        (InteractiveHashing.decodeBits j.spec.inputWidth) = some input := by
      rw [input_projection owner j closed, read]
    have jobsStep : localJobs owner (owner j.id) (j::jobs) = j :: localJobs owner (owner j.id) jobs := by
      simp [localJobs]
    simp [Function.update_self, jobsStep, NativeHonestTree.run, readLocal, List.take_of_length_le short.le, sent]
  | @previous j jobs done tail h i msg closed input t read completed rest ih =>
    by_cases selected : owner j.id = i
    · subst i
      have readLocal : (j.input.read (localDone owner (owner j.id) done)).bind
          (InteractiveHashing.decodeBits j.spec.inputWidth) = some input := by
        rw [input_projection owner j closed, read]
      have projected : localDone owner (owner j.id) (done ++ [⟨j.id,j.spec.record input j.seed t⟩]) =
          localDone owner (owner j.id) done ++ [⟨j.id,j.spec.record input j.seed t⟩] := by
        simp [localDone]
      have jobsStep : localJobs owner (owner j.id) (j::jobs) = j :: localJobs owner (owner j.id) jobs := by
        simp [localJobs]
      rw [Function.update_self, jobsStep, NativeHonestTree.run_completed_job _ _ _ _ _ _ readLocal completed]
      simpa only [projected] using ih
    · have projected : localDone owner i (done ++ [⟨j.id,j.spec.record input j.seed t⟩]) =
          localDone owner i done := by simp [localDone, selected]
      have jobsStep : localJobs owner i (j::jobs) = localJobs owner i jobs := by simp [localJobs, selected]
      rw [Function.update_of_ne (Ne.symm selected), jobsStep]
      simpa only [projected] using ih

omit [Fintype I] in
theorem activePrefix_of_send (jobs : List Job) (done : List Done) (wire : Transcript) (msg : Message)
    (closed : ∀ j ∈ jobs, localInput owner j) (sending : NativeHonestTree.run jobs done wire = .send msg) :
    ∃ h i, ActivePrefix owner jobs done wire h i msg := by
  induction jobs generalizing done wire with
  | nil => cases wire <;> simp [NativeHonestTree.run] at sending
  | cons j jobs ih =>
    cases read : (j.input.read done).bind (InteractiveHashing.decodeBits j.spec.inputWidth) with
    | none => simp [NativeHonestTree.run, read] at sending
    | some input =>
      cases current : j.spec.localRun input j.seed (wire.take j.spec.rounds) with
      | abort => simp [NativeHonestTree.run, read, current] at sending
      | send out =>
        have h : (wire.take j.spec.rounds).length < j.spec.rounds := (process_send_bounds current).1
        have short : wire.length < j.spec.rounds := by rw [List.length_take] at h; omega
        have message : out = msg := by simpa [NativeHonestTree.run, read, current] using sending
        rw [List.take_of_length_le short.le, message] at current
        exact ⟨_,_,.active (closed j (by simp)) input read short current⟩
      | complete t =>
        have head := (complete_exchange 0 (j.spec.label input j.seed) (wire.take j.spec.rounds) t current).1
        have restClosed (a : Job) (mem : a ∈ jobs) := closed a (by simp [mem])
        have tail := ih (done ++ [⟨j.id,j.spec.record input j.seed t⟩]) (wire.drop j.spec.rounds) restClosed
          (by simpa only [NativeHonestTree.run, read, current] using sending)
        obtain ⟨h,i,witness⟩ := tail
        have good : j.spec.localRun input j.seed (exchanges 0 t) = .complete t := head ▸ current
        rw [← List.take_append_drop j.spec.rounds wire, head]
        exact ⟨_,_,.previous (closed j (by simp)) input t read good witness⟩

/-- Projection depends only on public job tags, block lengths and wires. -/
def wireProjection (i : I) : List Job → Transcript → Transcript
  | [], _ => []
  | j::jobs, wire =>
    let rest := wireProjection i jobs (wire.drop j.spec.rounds)
    if owner j.id = i then wire.take j.spec.rounds ++ rest else rest

omit [Fintype I] in
@[simp] theorem wireProjection_empty (i : I) (jobs : List Job) : wireProjection owner i jobs [] = [] := by
  induction jobs with
  | nil => rfl
  | cons j jobs ih => simp [wireProjection, ih]

def activeOwner : List Job → ℕ → Option I
  | [], _ => none
  | j::jobs, n => if n < j.spec.rounds then some (owner j.id) else activeOwner jobs (n-j.spec.rounds)

omit [Fintype I] in
theorem ActivePrefix.project {jobs : List Job} {done : List Done} {wire : Transcript}
    {h : I → Transcript} {i : I} {msg : Message} (p : ActivePrefix owner jobs done wire h i msg) :
    activeOwner owner jobs wire.length = some i ∧ ∀ j, wireProjection owner j jobs wire = h j := by
  induction p with
  | @active j jobs done part msg closed input read short sent =>
    constructor
    · simp [activeOwner, short]
    · intro i
      have drop : part.drop j.spec.rounds = [] := List.drop_of_length_le short.le
      by_cases yes : owner j.id = i
      · subst i; simp [wireProjection, drop, List.take_of_length_le short.le]
      · simp [wireProjection, drop, yes, Function.update_of_ne (Ne.symm yes)]
  | @previous j jobs done tail h i msg closed input t read completed rest ih =>
    have size : (exchanges 0 t).length = j.spec.rounds := exchanges_length 0 t
    have drop : (exchanges 0 t ++ tail).drop j.spec.rounds = tail := by
      rw [← size, List.drop_left]
    have take : (exchanges 0 t ++ tail).take j.spec.rounds = exchanges 0 t := by
      rw [← size, List.take_left]
    constructor
    · simp [activeOwner, List.length_append, size, ih.1]
    · intro l
      by_cases yes : owner j.id = l
      · subst l; simp [wireProjection, take, drop, ih.2]
      · simp [wireProjection, drop, ih.2, yes, Function.update_of_ne (Ne.symm yes)]

omit [Fintype I] in
/-- Every active global serialized sender step is exactly the sender step
of the scheduled subtree on its projected native transcript. -/
theorem project_send (jobs : List Job) (done : List Done) (wire : Transcript) (msg : Message)
    (closed : ∀ j ∈ jobs, localInput owner j) (sending : NativeHonestTree.run jobs done wire = .send msg) :
    ∃ i, activeOwner owner jobs wire.length = some i ∧
      NativeHonestTree.run (localJobs owner i jobs) (localDone owner i done)
        (wireProjection owner i jobs wire) = .send msg := by
  obtain ⟨h,i,p⟩ := activePrefix_of_send owner jobs done wire msg closed sending
  refine ⟨i,p.project owner |>.1,?_⟩
  rw [(p.project owner).2 i]
  exact p.local_send owner

omit [Fintype I] in
/-- Every completed global path also projects to completed native local
logs. A parent's read of its children is preserved by that projection. -/
theorem project_authentic {jobs : List Job} {done records : List Done} {wire : Transcript}
    (A : Authentic jobs done wire records) (closed : ∀ j ∈ jobs, localInput owner j) (i : I) :
    Authentic (localJobs owner i jobs) (localDone owner i done)
      (wireProjection owner i jobs wire) (localDone owner i records) := by
  induction A with
  | empty => exact .empty _
  | @next j jobs done tail records input tr read complete rest ih =>
    have restClosed (job : Job) (mem : job ∈ jobs) := closed job (by simp [mem])
    have tailAuth := ih restClosed
    have size : (exchanges 0 tr).length = j.spec.rounds := exchanges_length 0 tr
    have drop : (exchanges 0 tr ++ tail).drop j.spec.rounds = tail := by rw [← size, List.drop_left]
    have take : (exchanges 0 tr ++ tail).take j.spec.rounds = exchanges 0 tr := by rw [← size, List.take_left]
    by_cases selected : owner j.id = i
    · subst i
      have localRead : (j.input.read (localDone owner (owner j.id) done)).bind
          (InteractiveHashing.decodeBits j.spec.inputWidth) = some input := by
        rw [input_projection owner j (closed j (by simp)), read]
      have projected : localDone owner (owner j.id) (done ++ [⟨j.id,j.spec.record input j.seed tr⟩]) =
          localDone owner (owner j.id) done ++ [⟨j.id,j.spec.record input j.seed tr⟩] := by simp [localDone]
      rw [projected] at tailAuth
      have jobsStep : localJobs owner (owner j.id) (j::jobs) = j :: localJobs owner (owner j.id) jobs := by simp [localJobs]
      rw [jobsStep]
      simp only [wireProjection, take, drop, ite_true]
      exact .next input tr localRead complete tailAuth
    · have projected : localDone owner i (done ++ [⟨j.id,j.spec.record input j.seed tr⟩]) =
          localDone owner i done := by simp [localDone, selected]
      have jobsStep : localJobs owner i (j::jobs) = localJobs owner i jobs := by simp [localJobs, selected]
      rw [jobsStep]
      simpa only [wireProjection, drop, ite_eq_right selected, projected] using tailAuth

omit [Fintype I] in
theorem project_complete {jobs : List Job} {done records : List Done} {wire : Transcript}
    (completed : NativeHonestTree.run jobs done wire = .complete records)
    (closed : ∀ j ∈ jobs, localInput owner j) (i : I) :
    NativeHonestTree.run (localJobs owner i jobs) (localDone owner i done)
      (wireProjection owner i jobs wire) = .complete (localDone owner i records) :=
  authentic_iff_complete.mp (project_authentic owner (authentic_iff_complete.mpr completed) closed i)

end Projection

end
end OwfCommit.NativeSubtreeHiding
