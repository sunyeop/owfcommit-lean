import OwfCommit.Recording.ResponseSampler.Link
import OwfCommit.Binding.Reduction.UniformCollision

/-! A recorded clock tick consists of capture, native send, and posterior update. -/
namespace OwfCommit.ResponseSamplerDriver

open ClassicalInteraction MeasuredProgramPlan ResponseSamplerLocal
open ResponseSamplerLink
open ResponseSamplerEmbed (route pull_route pull_constant)
open ProverInstruments NativeSenderOpening PrivateStopping
open HeavyParentInstrument EffectBound UniformCollision
open TwoPhaseCommitment (Schedule)
open KeyInjection (Tape Rest inject)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

variable {C : Circuit} {M : Type} {d k : ℕ}

abbrev Record (C : Circuit) (M : Type) := Transcript × C.Control × M
abbrev Emitted (C : Circuit) (M : Type) := Message × C.Control × M
abbrev Saved (C : Circuit) (M : Type) := Transcript × Emitted C M

structure Driver (C : Circuit) (M : Type) (d k : ℕ) where
  captureTime : ℕ
  sendTime : ℕ
  postTime : ℕ
  capture : ℕ → Transcript → C.Control → M → Plan (Option M) d k
  send : ℕ → Transcript → C.Control → Plan (Option (Message × C.Control)) d k
  post : ℕ → Transcript → Message → C.Control → M → Plan (Option M) d k

variable (P : Driver C M d k) (D : Recording C) (project : D.Memory → M)

def packet (x : Packet D) : Emitted C M := (x.digest,x.control,project x.memory)
def row (x : RowLabel D) : Record C M := (x.transcript,x.control,project x.memory)
def saved (x : SavedLabel D) : Saved C M := (x.transcript,packet D project x.packet)

abbrev Driver.block (P : Driver C M d k) := P.captureTime + P.sendTime + P.postTime

theorem routed {X Y α : Type} {m t : ℕ} {R S : Relation m d}
    {P : Plan (Option α) d k} {W : Program X m} {f : Y → α} {v : X → Option Y}
    (h : Live R S f P t (route W v)) :
    Live R S f P t (W.continueWith fun x => Program.pure (v x) m) := by
  intro B E hb he linked
  rw [pull_continueWith]
  simp only [pull_constant]
  exact h B E hb he linked

structure Ready (N : ℕ) where
  rel : ℕ → Relation C.memory d
  zero : ∀ j, rel j 0 0
  weaken : ∀ j A B, j < N → rel (j+1) A B → rel j A B
  post : ℕ → Transcript → Message → C.Control → D.Memory → Action D.Memory C.memory
  installed : D.postSend = some post
  capture : ∀ j, j < N → ∀ t c m, Live (rel j) (rel (j+1)) (fun y => project y.2)
    (P.capture j t c (project m)) P.captureTime (Program.send (D.capture j t c m))
  send : ∀ j, j < N → ∀ t c, Live (rel (j+1)) (rel (j+1)) id
    (P.send j t c) P.sendTime (Program.send (C.send j t c))
  after : ∀ j, j < N → ∀ t m c v, Live (rel (j+1)) (rel (j+1)) (fun y => project y.2)
    (P.post j t m c (project v)) P.postTime (Program.send (post j t m c v))

def before (j : ℕ) (p : Record C M) : Plan (Option (Emitted C M)) d k :=
  bind (P.capture j p.1 p.2.1 p.2.2) P.captureTime fun
    | none => constant none
    | some m => ResponseSamplerLocal.map (P.send j p.1 p.2.1)
        (Option.map fun x => (x.1,x.2,m))

def emit (j : ℕ) (p : Record C M) : Plan (Option (Emitted C M)) d k :=
  bind (before P j p) (P.captureTime + P.sendTime) fun
    | none => constant none
    | some e => ResponseSamplerLocal.map (P.post j p.1 e.1 e.2.1 e.2.2)
        (Option.map fun m => (e.1,e.2.1,m))

variable {N : ℕ} (h : Ready P D project N) {j : ℕ} (hj : j < N)

include hj in
theorem before_live (x : RowLabel D) :
    Live (h.rel j) (h.rel (j+1)) (packet D project)
      (before P j (row D project x)) (P.captureTime + P.sendTime) (emitBeforeCode D j x) := by
  unfold before emitBeforeCode
  apply (h.capture j hj x.transcript x.control x.memory).bind
  · rfl
  · rfl
  rintro ⟨_,m⟩
  apply routed
  exact (h.send j hj x.transcript x.control).change (g := packet D project) (h.zero _)
    (Option.map fun (m',c) => ⟨m',c,m⟩) (Option.map fun y => (y.1,y.2,project m))
    rfl rfl (by rintro ⟨_,_⟩; rfl)

include hj in
theorem emit_live (x : RowLabel D) :
    Live (h.rel j) (h.rel (j+1)) (packet D project)
      (emit P j (row D project x)) P.block (emitCode D j x) := by
  unfold emit emitCode Driver.block
  rw [h.installed]
  apply (before_live P D project h hj x).bind
  · rfl
  · rfl
  intro e
  apply routed
  exact (h.after j hj x.transcript e.digest e.control e.memory).change (g := packet D project) (h.zero _)
    (Option.map fun (_,mem) => ⟨e.digest,e.control,mem⟩) (Option.map fun m => (e.digest,e.control,m))
    rfl rfl (by rintro ⟨_,_⟩; rfl)

end
end OwfCommit.ResponseSamplerDriver
