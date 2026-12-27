import OwfCommit.Binding.WireSerialization
import OwfCommit.Extraction.SelectedSourceIH
import OwfCommit.Binding.SecondPhase.SecondJobGuard

/-! Compose guarded triangular jobs on their original adaptive sender.
The manuscript log omits prompt and acknowledgment packets. -/
namespace OwfCommit.WireComposition

open InteractiveHashing NativeHonestTree NativeTreeProtocol NativeTape.Reader
open NativeSenderOpening PrivateStopping CausalIH GuardedJobIH ParentCountingLaw
open scoped Classical

open private OwfCommit.GuardedJobIH.pivotOffset from OwfCommit.Binding.GuardedJobIH

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

abbrev Log : Jobs → Type
  | [] => Unit
  | (_,N)::rest => PublicTranscript N.challenges N.outputWidth × Log rest

def padded : (jobs : Jobs) → Log jobs → Transcript
  | [], _ => []
  | _::rest, (τ,ts) => exchanges 0 τ ++ padded rest ts

def manuscript : (jobs : Jobs) → Log jobs → Transcript
  | [], _ => []
  | _::rest, (τ,ts) => encodeFrom 0 τ ++ manuscript rest ts

def decodePadded : (jobs : Jobs) → Transcript → Option (Log jobs)
  | [], wire => if wire.isEmpty then some () else none
  | (_,N)::rest, wire => do
    let τ ← WireSerialization.decodeJob N.challenges N.outputWidth 0 (wire.take N.rounds)
    let ts ← decodePadded rest (wire.drop N.rounds)
    pure (τ,ts)

def decodeManuscript : (jobs : Jobs) → Transcript → Option (Log jobs)
  | [], wire => if wire.isEmpty then some () else none
  | (_,N)::rest, wire => do
    let τ ← decodeFrom N.challenges N.outputWidth 0 (wire.take N.challenges)
    let ts ← decodeManuscript rest (wire.drop N.challenges)
    pure (τ,ts)

private theorem manuscript_length {m k : ℕ} (position : ℕ) (τ : PublicTranscript m k) :
    (encodeFrom position τ).length = m := by
  induction m generalizing position with
  | zero => rfl
  | succ m ih =>
    obtain ⟨⟨h,b⟩,rest⟩ := τ
    simp [encodeFrom,ih]

@[simp] theorem padded_length (jobs : Jobs) (ts : Log jobs) : (padded jobs ts).length = clock jobs := by
  induction jobs with
  | nil => rfl
  | cons job jobs ih =>
    obtain ⟨id,N⟩ := job
    obtain ⟨τ,ts⟩ := ts
    simp [padded,clock,NodeSpec.rounds,exchanges_length,ih]

@[simp] theorem decodePadded_log (jobs : Jobs) (ts : Log jobs) :
    decodePadded jobs (padded jobs ts) = some ts := by
  induction jobs with
  | nil => cases ts; rfl
  | cons job jobs ih =>
    obtain ⟨id,N⟩ := job
    obtain ⟨τ,ts⟩ := ts
    have size : (exchanges 0 τ).length = N.rounds := exchanges_length 0 τ
    simp [padded,decodePadded,← size,ih]

@[simp] theorem decodeManuscript_log (jobs : Jobs) (ts : Log jobs) :
    decodeManuscript jobs (manuscript jobs ts) = some ts := by
  induction jobs with
  | nil => cases ts; rfl
  | cons job jobs ih =>
    obtain ⟨id,N⟩ := job
    obtain ⟨τ,ts⟩ := ts
    have size : (encodeFrom 0 τ).length = N.challenges := manuscript_length 0 τ
    simp [manuscript,decodeManuscript,← size,ih]

def compress (jobs : Jobs) (wire : Transcript) : Option Transcript :=
  (decodePadded jobs wire).map (manuscript jobs)

def expand (jobs : Jobs) (wire : Transcript) : Option Transcript :=
  (decodeManuscript jobs wire).map (padded jobs)

theorem compress_padded (jobs : Jobs) (ts : Log jobs) :
    compress jobs (padded jobs ts) = some (manuscript jobs ts) := by
  simp [compress]

theorem expand_manuscript (jobs : Jobs) (ts : Log jobs) :
    expand jobs (manuscript jobs ts) = some (padded jobs ts) := by
  simp [expand]

variable {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (n : ℕ)

private theorem bind_supported {X Y : Type} (μ : PMF X) (f g : X → PMF Y)
    (h : ∀ x ∈ μ.support, f x = g x) : μ.bind f = μ.bind g := by
  apply (PMF.bindOnSupport_eq_bind μ f).symm.trans
  refine Eq.trans ?_ (PMF.bindOnSupport_eq_bind μ g)
  apply congrArg (PMF.bindOnSupport μ)
  funext a live
  exact h a live

private def one (j : ℕ) (N : NodeSpec) (p : Row D) :
    PMF (Option (PublicTranscript N.challenges N.outputWidth × Row D)) :=
  ((wireSender C (R.valid n) j).run N.challenges N.outputWidth 0 (wireState D p)).map
    (Option.map fun x => (x.1,putMemory D p.memory x.2))

private theorem one_history (j : ℕ) (N : NodeSpec) (p q : Row D)
    (τ : PublicTranscript N.challenges N.outputWidth)
    (hit : some (τ,q) ∈ (one D R n j N p).support) :
    q.transcript = p.transcript ++ exchanges 0 τ := by
  rw [one,wireSender_run,Nat.mul_zero,Nat.add_zero,PMF.map_bind,PMF.mem_support_bind_iff] at hit
  obtain ⟨coins,_,hit⟩ := hit
  rw [PMF.mem_support_map_iff] at hit
  obtain ⟨out,reached,eq⟩ := hit
  rcases out with _ | ⟨u,s⟩
  · cases eq
  · cases eq
    exact wireReplay_history C (R.valid n) reached

private theorem freshRows_abort (m k pos j : ℕ) : freshRows D R n m k pos j none = PMF.pure none := by
  induction m generalizing pos j with
  | zero => rfl
  | succ m ih => simp [freshRows,step,ih]

private theorem freshJobs_abort (jobs : Jobs) (j : ℕ) : freshJobs D R n jobs j none = PMF.pure none := by
  induction jobs generalizing j with
  | nil => rfl
  | cons job jobs ih =>
    obtain ⟨id,N⟩ := job
    simp [freshJobs,freshRows_abort,ih]

/-- Run successive causal senders. Each new job uses the posterior,
private control, and complete public history of the previous job. -/
def causal : (jobs : Jobs) → (j : ℕ) → Option (Row D) → PMF (Option (Log jobs × Row D))
  | [], _, p => PMF.pure (p.map ((),·))
  | _::_, _, none => PMF.pure none
  | (_,N)::rest, j, some p => (one D R n j N p).bind fun
    | none => PMF.pure none
    | some (τ,q) => (causal rest (j+N.rounds) (some q)).map (Option.map fun (ts,r) => ((τ,ts),r))

theorem causal_history (jobs : Jobs) (j : ℕ) (p : Option (Row D)) (ts : Log jobs) (q : Row D)
    (hit : some (ts,q) ∈ (causal D R n jobs j p).support) :
    ∃ start, p = some start ∧ q.transcript = start.transcript ++ padded jobs ts := by
  induction jobs generalizing j p q with
  | nil =>
    cases p with
    | none => simp [causal] at hit
    | some p =>
      cases ts
      simp only [causal,Option.map_some,PMF.mem_support_pure_iff,Option.some.injEq,Prod.mk.injEq] at hit
      exact ⟨p,rfl,by rw [hit.2]; simp [padded]⟩
  | cons job jobs ih =>
    obtain ⟨id,N⟩ := job
    cases p with
    | none => simp [causal] at hit
    | some p =>
      rw [causal,PMF.mem_support_bind_iff] at hit
      obtain ⟨head,reached,hit⟩ := hit
      rcases head with _ | ⟨τ,middle⟩
      · simp at hit
      · rw [PMF.mem_support_map_iff] at hit
        obtain ⟨out,done,eq⟩ := hit
        rcases out with _ | ⟨tail,last⟩
        · cases eq
        · change some ((τ,tail),last) = some (ts,q) at eq
          have pair := Option.some.inj eq
          obtain ⟨start,start_eq,history⟩ := ih (j+N.rounds) (some middle) tail last done
          have atMiddle := Option.some.inj start_eq
          subst start
          have lastEq : last = q := congrArg Prod.snd pair
          have logEq : (τ,tail) = ts := congrArg Prod.fst pair
          subst q
          subst ts
          refine ⟨p,rfl,?_⟩
          rw [history,one_history D R n j N p middle τ reached]
          simp [padded,List.append_assoc]

/-- The public format at the current slots. The prefix requirement allows
the format of later jobs to depend on a previously selected public branch. -/
def Guarded (origin : Transcript) (jobs : Jobs) (j : ℕ) : Prop :=
  ∀ (left right : Jobs) (id : ℕ) (N : NodeSpec), jobs = left ++ (id,N)::right →
    ∀ (a : ℕ) (_ : a < N.challenges) (b : Bool) (t : Transcript) (word : Message),
      origin <+: t → t.length = j + clock left + 2*a + OwfCommit.GuardedJobIH.pivotOffset b →
      R.senderOK n t word = true → pivotGuard b word = true

private theorem split_job {α : Type} {left right before after : List α} {job : α}
    (split : left ++ right = before ++ job :: after) :
    (∃ more, left = before ++ job :: more) ∨
      (∃ extra, before = left ++ extra ∧ right = extra ++ job :: after) := by
  induction left generalizing before with
  | nil => exact Or.inr ⟨before,rfl,split⟩
  | cons x xs ih =>
    cases before with
    | nil =>
      have head : x = job := (List.cons.inj split).1
      exact Or.inl ⟨xs,by rw [head]; rfl⟩
    | cons y ys =>
      obtain ⟨rfl,tail⟩ := List.cons.inj split
      rcases ih tail with ⟨more,found⟩ | ⟨extra,size,rest⟩
      · exact Or.inl ⟨more,congrArg (x::·) found⟩
      · exact Or.inr ⟨extra,congrArg (x::·) size,rest⟩

theorem guarded_append (origin : Transcript) (left right : Jobs) (j : ℕ)
    (first : Guarded R n origin left j) (second : Guarded R n origin right (j+clock left)) :
    Guarded R n origin (left++right) j := by
  intro before after id N split a early b t word extended time sent
  rcases split_job split with ⟨more,found⟩ | ⟨extra,found,rest⟩
  · exact first before more id N found a early b t word extended time sent
  · apply second extra after id N rest a early b t word extended _ sent
    simpa [found,clock,Nat.add_assoc] using time

private theorem one_wire (j : ℕ) (N : NodeSpec) (p : Row D)
    (atClock : p.transcript.length = j)
    (guard : ∀ (a : ℕ) (_ : a < N.challenges) (b : Bool) (t : Transcript) (word : Message),
      p.transcript <+: t → t.length = j + 2*a + OwfCommit.GuardedJobIH.pivotOffset b →
      R.senderOK n t word = true → pivotGuard b word = true) :
    (one D R n j N p).map (Option.map Prod.snd) =
      freshRows D R n N.challenges N.outputWidth 0 j (some p) := by
  rw [one,wireSender_run,Nat.mul_zero,Nat.add_zero,PMF.map_bind,PMF.map_bind,← freshRows_eq]
  apply congrArg (PMF.bind _)
  funext coins
  have law := drive_replay_from D R n _ _ 0 j coins (wireState D p) p.memory atClock guard
  change drive D R n j (rowReplies 0 coins) (some p) = _ at law
  rw [law,PMF.map_comp]
  apply congrArg (fun f => (wireReplay C (R.valid n) _ _ 0 j coins (wireState D p)).map f)
  funext o
  cases o <;> rfl

theorem causal_wire (jobs : Jobs) (j : ℕ) (p : Option (Row D))
    (atClock : ∀ r, p = some r → r.transcript.length = j)
    (guard : ∀ r, p = some r → Guarded R n r.transcript jobs j) :
    (causal D R n jobs j p).map (Option.map Prod.snd) = freshJobs D R n jobs j p := by
  induction jobs generalizing j p with
  | nil => cases p <;> simp [causal,freshJobs,PMF.pure_map]
  | cons job jobs ih =>
    obtain ⟨id,N⟩ := job
    cases p with
    | none => rw [causal,PMF.pure_map,freshJobs_abort]; rfl
    | some p =>
      have head := guard p rfl [] jobs id N rfl
      simp only [clock,List.map_nil,List.sum_nil,Nat.add_zero] at head
      rw [causal,PMF.map_bind,freshJobs,← one_wire D R n j N p (atClock p rfl) head,PMF.bind_map]
      apply bind_supported
      intro out reached
      rcases out with _ | ⟨τ,q⟩
      · simp [PMF.pure_map,freshJobs_abort]
      · have history := one_history D R n j N p q τ reached
        have time : q.transcript.length = j+N.rounds := by
          rw [history,List.length_append,atClock p rfl,exchanges_length]
          rfl
        simp only [PMF.map_comp]
        have tag : Option.map Prod.snd ∘ Option.map (fun (x : Log jobs × Row D) => ((τ,x.1),x.2)) =
            (Option.map Prod.snd : Option (Log jobs × Row D) → _) := by
          funext o
          cases o <;> rfl
        rw [tag]
        apply ih (j+N.rounds) (some q)
        · intro r eq
          cases eq
          exact time
        · intro r eq left right next M split a early b t word extension atSlot sent
          cases eq
          have extension₀ : p.transcript <+: q.transcript := ⟨exchanges 0 τ,history.symm⟩
          apply guard p rfl ((id,N)::left) right next M (by simpa using congrArg ((id,N)::·) split)
            a early b t word (extension₀.trans extension) _ sent
          simpa [clock,Nat.add_assoc] using atSlot

/-- Decode just the selected job suffix of the original public transcript.
The full native row is carried on both sides, including its posterior. -/
def decodeReport (jobs : Jobs) (j : ℕ) : Option (Row D) → Option (Log jobs × Row D) :=
  fun o => o.bind fun q => (decodePadded jobs (q.transcript.drop j)).map (·,q)

theorem wire_causal (jobs : Jobs) (j : ℕ) (p : Option (Row D))
    (atClock : ∀ r, p = some r → r.transcript.length = j)
    (guard : ∀ r, p = some r → Guarded R n r.transcript jobs j) :
    (freshJobs D R n jobs j p).map (decodeReport D jobs j) = causal D R n jobs j p := by
  rw [← causal_wire D R n jobs j p atClock guard,PMF.map_comp]
  unfold PMF.map
  conv_rhs => rw [← PMF.bind_pure (causal D R n jobs j p)]
  apply bind_supported
  intro o h
  rcases o with _ | ⟨ts,q⟩
  · rfl
  · obtain ⟨start,eq,history⟩ := causal_history D R n jobs j p ts q h
    have time := atClock start eq
    have suffix : q.transcript.drop j = padded jobs ts := by
      rw [← time,history,List.drop_left]
    simp [Function.comp_def,decodeReport,suffix]

/-- The compact output holds only the manuscript rows, original private
control, posterior and recording memory. It contains no dummy packets. -/
structure Compact (jobs : Jobs) where
  jobsLog : Log jobs
  control : C.Control
  state : ProverInstruments.State C.memory
  memory : D.Memory

def compact {jobs : Jobs} (ts : Log jobs × Row D) : Compact D jobs :=
  ⟨ts.1,ts.2.control,ts.2.state,ts.2.memory⟩

def restore {jobs : Jobs} (origin : Transcript) (out : Compact D jobs) : Row D :=
  ⟨origin ++ padded jobs out.jobsLog,out.control,out.state,out.memory⟩

def manuscriptReport {jobs : Jobs} (out : Compact D jobs) : Transcript :=
  manuscript jobs out.jobsLog

/-- Decode and remove the reserved packets from the native execution. -/
theorem native_compact (jobs : Jobs) (j : ℕ) (p : Row D) (atClock : p.transcript.length = j)
    (format : Guarded R n p.transcript jobs j) :
    (freshJobs D R n jobs j (some p)).map (Option.map (compact D) ∘ decodeReport D jobs j) =
      (causal D R n jobs j (some p)).map (Option.map (compact D)) := by
  rw [← PMF.map_comp,wire_causal D R n]
  · intro q eq
    cases eq
    exact atClock
  · intro q eq
    cases eq
    exact format

/-- Insert the unique padded job packets back into the compact execution.
This recovers the actual native state and abort distribution. -/
theorem compact_native (jobs : Jobs) (j : ℕ) (p : Row D) (atClock : p.transcript.length = j)
    (format : Guarded R n p.transcript jobs j) :
    ((causal D R n jobs j (some p)).map (Option.map (compact D))).map
        (Option.map (restore D p.transcript)) = freshJobs D R n jobs j (some p) := by
  have law := causal_wire D R n jobs j (some p) (fun q eq => by cases eq; exact atClock)
    (fun q eq => by cases eq; exact format)
  rw [← law,PMF.map_comp]
  simp only [PMF.map]
  apply bind_supported
  intro o seen
  rcases o with _ | ⟨ts,q⟩
  · rfl
  · obtain ⟨start,eq,history⟩ := causal_history D R n jobs j (some p) ts q seen
    cases eq
    have rows : restore D p.transcript (compact D (ts,q)) = q := by
      cases q
      simp only [restore,compact]
      rw [← history]
    simp [Function.comp_def,rows]

/-- The receiver can use its actual up-front job tape or expose the rows
one at a time. Subsequent adaptive circuits see the same decoded record. -/
theorem native_tape_causal (jobs : Jobs) (j : ℕ) (p : Row D) (atClock : p.transcript.length = j)
    (format : Guarded R n p.transcript jobs j) :
    ((ParentJobCoins.wordLaw jobs).bind (fun words => drive D R n j words (some p))).map
        (decodeReport D jobs j) = causal D R n jobs j (some p) := by
  rw [freshJobs_eq]
  apply wire_causal D R n
  · intro q eq
    cases eq
    exact atClock
  · intro q eq
    cases eq
    exact format

section Adaptive

variable {H X : Type} (jobs : H → Jobs) (clockAt : H → ℕ)

/-- Sample the earlier interaction before choosing a job list. The tag
may include the branch decision and the public input to the continuation. -/
def afterPrefix (prefixLaw : PMF (Option (H × Row D)))
    (run : ∀ h, Row D → PMF (Option (Log (jobs h) × Row D))) :
    PMF (Option ((h : H) × (Log (jobs h) × Row D))) :=
  prefixLaw.bind fun
    | none => PMF.pure none
    | some (h,p) => (run h p).map (Option.map (Sigma.mk h))

theorem adaptive_prefix (prefixLaw : PMF (Option (H × Row D)))
    (reached : ∀ h p, some (h,p) ∈ prefixLaw.support → p.transcript.length = clockAt h)
    (formats : ∀ h p, some (h,p) ∈ prefixLaw.support →
      Guarded R n p.transcript (jobs h) (clockAt h)) :
    afterPrefix D jobs prefixLaw (fun h p =>
      (freshJobs D R n (jobs h) (clockAt h) (some p)).map (decodeReport D (jobs h) (clockAt h))) =
    afterPrefix D jobs prefixLaw (fun h p => causal D R n (jobs h) (clockAt h) (some p)) := by
  unfold afterPrefix
  apply bind_supported
  intro o supported
  rcases o with _ | ⟨h,p⟩
  · rfl
  · apply congrArg (PMF.map (Option.map (Sigma.mk h)))
    apply wire_causal D R n
    · intro q eq
      cases eq
      exact reached h p supported
    · intro q eq
      cases eq
      exact formats h p supported

/-- The tail can use every decoded job and the sender's actual posterior.
The abort outcome is available to the tail as well. -/
theorem adaptive_tail (prefixLaw : PMF (Option (H × Row D)))
    (reached : ∀ h p, some (h,p) ∈ prefixLaw.support → p.transcript.length = clockAt h)
    (formats : ∀ h p, some (h,p) ∈ prefixLaw.support → Guarded R n p.transcript (jobs h) (clockAt h))
    (tail : Option ((h : H) × (Log (jobs h) × Row D)) → PMF X) :
    (afterPrefix D jobs prefixLaw (fun h p =>
      (freshJobs D R n (jobs h) (clockAt h) (some p)).map (decodeReport D (jobs h) (clockAt h)))).bind tail =
    (afterPrefix D jobs prefixLaw (fun h p => causal D R n (jobs h) (clockAt h) (some p))).bind tail :=
  congrArg (fun μ => μ.bind tail) (adaptive_prefix D R n jobs clockAt prefixLaw reached formats)

end Adaptive

private theorem drive_reached (j : ℕ) (words : List Message) (p : Option (Row D)) (q : Row D)
    (valid : ∀ r, p = some r → R.valid n r.transcript = true)
    (seen : some q ∈ (drive D R n j words p).support) :
    ∃ start, p = some start ∧ start.transcript <+: q.transcript ∧
      q.transcript.length = start.transcript.length + words.length ∧ R.valid n q.transcript = true := by
  induction words generalizing j p with
  | nil =>
    rw [drive,PMF.mem_support_pure_iff] at seen
    exact ⟨q,seen.symm,⟨[],by simp⟩,by simp,valid q seen.symm⟩
  | cons word words ih =>
    obtain ⟨mid,first,last⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
    have next (r : Row D) (eq : mid = some r) :
        ∃ start, p = some start ∧ start.transcript <+: r.transcript ∧
          r.transcript.length = start.transcript.length+1 ∧ R.valid n r.transcript = true := by
      rw [eq] at first
      rcases p with _ | start
      · simp [step] at first
      · obtain ⟨out,_,reported⟩ := (PMF.mem_support_map_iff _ _ _).mp first
        rcases out with _ | ⟨msg,c,ρ⟩
        · cases reported
        · let reply := if R.valid n start.transcript && R.senderOK n start.transcript msg then word else []
          let t := start.transcript ++ [(msg,reply)]
          change (if R.valid n t then some (⟨t,c,ρ,start.memory⟩ : Row D) else none) = some r at reported
          by_cases permitted : R.valid n t = true
          · rw [ite_eq_left permitted] at reported
            cases Option.some.inj reported
            exact ⟨start,rfl,⟨_,rfl⟩,by simp [t],permitted⟩
          · rw [ite_eq_right permitted] at reported
            contradiction
    obtain ⟨r,atMid,cut,clocked,safe⟩ := ih (j+1) mid (fun r eq => (next r eq).choose_spec.2.2.2) last
    obtain ⟨start,atStart,head,headLength,_⟩ := next r atMid
    exact ⟨start,atStart,head.trans cut,by rw [clocked,headLength,List.length_cons]; omega,safe⟩

section Protocol

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
  (normal : (ProtocolGrid.schedule K f).normal n = true)
  (i : Fin ((ProtocolGrid.schedule K f).copies.count n))

local notation "shape" => SourceCompletion.shape K f n normal i
local notation "rule" => ExchangeGrammar.rule K f
local notation "sourceStart" => SelectedSourceIH.copyStart K f n i
local notation "parentStart" => GuardedJobIH.jobClock K f n normal i []
local notation "secondStart" => SecondJobGuard.start K f n i []

theorem source_guard (origin : Transcript) :
    Guarded rule n origin (firstSources shape) sourceStart := by
  intro left right id N split a early b t msg _ time sent
  rwa [← SelectedSourceIH.senderOK_at_source K f n normal i left right id N split a early b t msg time]

theorem parent_guard (origin : Transcript) :
    Guarded rule n origin (firstParents shape) parentStart := by
  intro left right id N split a early b t msg _ time sent
  have slot : t.length = FreshParent.sourceCut K f n normal i + clock left + 2*a +
      OwfCommit.GuardedJobIH.pivotOffset b := by
    simpa [GuardedJobIH.jobClock,clock] using time
  rwa [← GuardedJobIH.senderOK_at_parent K f n normal i left right id N split a early b t msg slot]

theorem first_guard (origin : Transcript) :
    Guarded rule n origin (firstSources shape ++ firstParents shape) sourceStart := by
  apply guarded_append rule n origin (firstSources shape) (firstParents shape) sourceStart
    (source_guard n K f normal i origin)
  simpa [GuardedJobIH.jobClock,FreshParent.sourceCut,SourceCompletion.boundary,
    SourceCompletion.sourceRounds,clock] using parent_guard n K f normal i origin

theorem second_guard (origin : Transcript) (atClock : origin.length = secondStart)
    (branch : (origin[SecondJobGuard.branchIndex K f n i]?).map Prod.snd = some [true]) :
    Guarded rule n origin (secondOrder shape) secondStart := by
  intro left right id N split a early b t msg prefixWire time sent
  have within : SecondJobGuard.branchIndex K f n i < origin.length := by
    rw [atClock]
    unfold SecondJobGuard.branchIndex SecondJobGuard.start
    omega
  have chosen : (t[SecondJobGuard.branchIndex K f n i]?).map Prod.snd = some [true] := by
    obtain ⟨extra,rfl⟩ := prefixWire
    rwa [List.getElem?_append_left within]
  have slot : t.length = SecondJobGuard.start K f n i left + 2*a +
      OwfCommit.GuardedJobIH.pivotOffset b := by
    simpa [SecondJobGuard.start,clock,Nat.add_assoc] using time
  rwa [← SecondJobGuard.senderOK K f n normal i left right id N split a early b t msg chosen slot]

/-- The original native law of all source jobs of the selected copy. -/
theorem source_jobs (p : Row D) (atClock : p.transcript.length = sourceStart) :
    (freshJobs D rule n (firstSources shape) sourceStart (some p)).map
      (decodeReport D (firstSources shape) sourceStart) =
      causal D rule n (firstSources shape) sourceStart (some p) := by
  apply wire_causal D rule n
  · intro q eq
    cases eq
    exact atClock
  · intro q _
    exact source_guard n K f normal i q.transcript

/-- The original native law for all parent jobs before the public mask. -/
theorem parent_jobs (p : Row D) (atClock : p.transcript.length = parentStart) :
    (freshJobs D rule n (firstParents shape) parentStart (some p)).map
      (decodeReport D (firstParents shape) parentStart) =
      causal D rule n (firstParents shape) parentStart (some p) := by
  apply wire_causal D rule n
  · intro q eq
    cases eq
    exact atClock
  · intro q _
    exact parent_guard n K f normal i q.transcript

/-- All first-phase jobs, from the start of the selected copy to its mask.
The parent sender acts on the actual source posterior. -/
theorem first_jobs (p : Row D) (atClock : p.transcript.length = sourceStart) :
    (freshJobs D rule n (firstSources shape ++ firstParents shape) sourceStart (some p)).map
      (decodeReport D (firstSources shape ++ firstParents shape) sourceStart) =
      causal D rule n (firstSources shape ++ firstParents shape) sourceStart (some p) := by
  apply wire_causal D rule n
  · intro q eq
    cases eq
    exact atClock
  · intro q _
    exact first_guard n K f normal i q.transcript

/-- All second-branch jobs on their actual public digest-round choice. -/
theorem second_jobs (p : Row D) (atClock : p.transcript.length = secondStart)
    (branch : (p.transcript[SecondJobGuard.branchIndex K f n i]?).map Prod.snd = some [true]) :
    (freshJobs D rule n (secondOrder shape) secondStart (some p)).map
      (decodeReport D (secondOrder shape) secondStart) =
      causal D rule n (secondOrder shape) secondStart (some p) := by
  apply wire_causal D rule n
  · intro q eq
    cases eq
    exact atClock
  · intro q eq
    cases eq
    exact second_guard n K f normal i p.transcript atClock branch

local notation "S" => ProtocolGrid.schedule K f

/-- The native sender still runs on each reserved branch-one clock, with
its actual private transitions. The receiver supplies the prescribed blanks. -/
def branchOne (p : Row D) : PMF (Option (Row D)) :=
  drive D rule n secondStart (List.replicate ((S).secondRounds n+1) []) (some p)

theorem branchOne_history (p q : Row D) (time : p.transcript.length = secondStart)
    (valid : (rule).valid n p.transcript = true)
    (chosen : (p.transcript[SecondJobGuard.branchIndex K f n i]?).map Prod.snd ≠ some [true])
    (seen : some q ∈ (branchOne D n K f i p).support) :
    q.transcript = p.transcript ++
      WireSerialization.branchOnePadding (WireSerialization.formatAt K f n
        ((ProtocolGrid.normal_iff K f n).mp normal) i) := by
  let fit := (ProtocolGrid.normal_iff K f n).mp normal
  let fmt := WireSerialization.formatAt K f n fit i
  let off := i.val * (S).copies.span n
  let front := p.transcript.drop off
  have actual := (ExchangeGrammar.grammarAt K f n fit ((S).copies.pair n i).1 ((S).copies.pair n i).2).1
  have first : fmt.firstRounds = (S).firstRounds n := actual.1
  have pLength : p.transcript.length = off + ((S).firstRounds n+3) := by
    simpa [SecondJobGuard.start,clock,off,Nat.add_assoc] using time
  have frontLength : front.length = (S).firstRounds n+3 := by
    rw [show front.length = p.transcript.length-off from List.length_drop,pLength,Nat.add_sub_cancel_left]
  obtain ⟨start,start_eq,prefixWire,length,checked⟩ := drive_reached D rule n secondStart
    (List.replicate ((S).secondRounds n+1) []) (some p) q (fun r eq => by cases eq; exact valid) seen
  have same := (Option.some.inj start_eq).symm
  subst start
  obtain ⟨suffix,history⟩ := prefixWire
  have suffixLength : suffix.length = (S).secondRounds n+1 := by
    rw [← history,List.length_append,List.length_replicate] at length
    omega
  let before := p.transcript.take off
  let wire := front ++ suffix
  have beforeClock : before.length = off := by
    simp [before,List.length_take,pLength]
  have blockLength : wire.length = (S).copies.span n := by
    rw [show wire.length = front.length+suffix.length from List.length_append,frontLength,suffixLength]
    change (S).firstRounds n+3+((S).secondRounds n+1) = (S).firstRounds n+3+(S).secondRounds n+1
    omega
  have all : before ++ wire = q.transcript := by
    change p.transcript.take off ++ (p.transcript.drop off ++ suffix) = q.transcript
    rw [← List.append_assoc,List.take_append_drop]
    exact history
  have side : fmt.choseSecond wire = false := by
    apply Bool.eq_false_iff.mpr
    intro selected
    have existsInFront : fmt.firstRounds+1 < front.length := by rw [first,frontLength]; omega
    unfold ExchangeGrammar.CopyFormat.choseSecond at selected
    rw [show wire = front++suffix from rfl,List.getElem?_append_left existsInFront,
      show front = p.transcript.drop off from rfl,List.getElem?_drop,first] at selected
    exact chosen (beq_iff_eq.mp selected)
  have tail := WireSerialization.guarded_branchOne_padding K f n fit i
    beforeClock blockLength (all.symm ▸ checked) side
  have erased : wire.drop (fmt.firstRounds+3) = suffix := by
    rw [first,← frontLength,show wire = front++suffix from rfl,List.drop_left]
  rw [erased] at tail
  exact history.symm.trans (congrArg (p.transcript++·) tail)

/-- Perform all private branch-one transitions without exposing any extra
packet. A later padded operation can reconstruct the reserved transcript. -/
def branchOnePrivate (p : Row D) : PMF (Option (C.Control × ProverInstruments.State C.memory × D.Memory)) :=
  (branchOne D n K f i p).map (Option.map fun q => (q.control,q.state,q.memory))

theorem branchOnePrivate_restore (p : Row D) (time : p.transcript.length = secondStart)
    (valid : (rule).valid n p.transcript = true)
    (chosen : (p.transcript[SecondJobGuard.branchIndex K f n i]?).map Prod.snd ≠ some [true]) :
    (branchOnePrivate D n K f i p).map (Option.map fun x =>
      (⟨p.transcript ++ WireSerialization.branchOnePadding
        (WireSerialization.formatAt K f n ((ProtocolGrid.normal_iff K f n).mp normal) i),
          x.1,x.2.1,x.2.2⟩ : Row D)) = branchOne D n K f i p := by
  rw [branchOnePrivate,PMF.map_comp]
  simp only [PMF.map]
  conv_rhs => rw [← PMF.bind_pure (branchOne D n K f i p)]
  apply bind_supported
  intro o seen
  rcases o with _ | q
  · rfl
  · have history := branchOne_history D n K f normal i p q time valid chosen seen
    cases q
    simp [Function.comp_def,← history]

end Protocol

end
end OwfCommit.WireComposition
