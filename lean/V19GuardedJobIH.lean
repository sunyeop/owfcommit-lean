import V19CausalIH
import V19ParentCountingLaw
import V19TreeCandidates

/-! At each real parent job the native guarded sender and the causal IH
replay use the same measured sends, replies and surviving quantum register. -/
namespace OwfCommit.V19GuardedJobIH

open InteractiveHashing NativeHonestTree NativeTreeProtocol NativeTape.Reader
open TwoPhaseCommitment V19KeyInjection V19PrivateStopping NativeSenderOpening ProverInstruments
open scoped Classical ENNReal

open private OwfCommit.V19Abort.next_copy OwfCommit.V19Abort.localNext OwfCommit.V19Abort.next from V19Abort
open private OwfCommit.V19CausalIH.wireExchange_history OwfCommit.V19CausalIH.singleton from V19CausalIH
open private OwfCommit.V19FreshParent.interval_clock from V19FreshParent

noncomputable section

def pivotGuard (answer : Bool) (word : Message) : Bool := if answer then word.length == 1 else word.isEmpty

private def pivotOffset (answer : Bool) : ℕ := if answer then 1 else 0

private theorem pivotOffset_le (answer : Bool) : pivotOffset answer ≤ 1 := by cases answer <;> decide

private theorem row_guard (m k pos pivot : ℕ) (early : pivot < m) (answer : Bool) (word : Message) :
    (((V19Abort.rowRules m k pos)[2*pivot+pivotOffset answer]?).map
      (fun R => R.senderOK word)) = some (pivotGuard answer word) := by
  induction m generalizing pos pivot with
  | zero => omega
  | succ m ih =>
    cases pivot with
    | zero => cases answer <;> rfl
    | succ pivot =>
      rw [show 2*(pivot+1)+pivotOffset answer = 2*pivot+pivotOffset answer+1+1 by omega]
      exact ih (pos+1) pivot (Nat.lt_of_succ_lt_succ early)

section Grammar

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : V19Grid.KeyWire F) (f : FunctionFamily d)
  (n : ℕ) (normal : (V19Grid.schedule K f).normal n = true)

private abbrev A := V19Grid.schedule K f
variable (i : Fin ((A K f).copies.count n))
private abbrev shape := V19SourceClock.shape K f n normal i
private abbrev src := V19FreshParent.sourceCut K f n normal i
private abbrev R := V19Abort.rule K f

/-- This is the actual sender check in the selected parent job, at either
of its two wire clocks. The public grammar fixes the shape before any draw. -/
theorem senderOK_at_parent (prior later : Jobs) (id : ℕ) (N : NodeSpec)
    (partition : V19ParentJobCoins.jobs K f n normal i = prior ++ (id,N) :: later)
    (pivot : ℕ) (early : pivot < N.challenges) (answer : Bool) (t : Transcript) (word : Message)
    (clock : t.length = src K f n normal i + clock prior + 2*pivot + pivotOffset answer) :
    (R K f).senderOK n t word = pivotGuard answer word := by
  let T := A K f
  let offset := i.val * T.copies.span n
  let pre := t.take offset
  let loc := t.drop offset
  let sh := shape K f n normal i
  let inputs := firstSources sh ++ prior
  let fmt := V19Abort.copyFormat sh (T.setup n)
  let rules := V19Abort.phaseRules inputs
  let delta := 2*pivot+pivotOffset answer
  have h := (V19Grid.normal_iff K f n).mp normal
  have position : t.length = offset+NativeTreeProtocol.clock inputs+delta := by
    change t.length = offset+NativeTreeProtocol.clock (firstSources sh)+NativeTreeProtocol.clock prior+2*pivot+pivotOffset answer at clock
    have separate : NativeTreeProtocol.clock inputs = NativeTreeProtocol.clock (firstSources sh) + NativeTreeProtocol.clock prior := by
      simp [inputs,NativeTreeProtocol.clock]
    rw [separate]
    omega
  have start : offset ≤ t.length := by rw [position]; omega
  have np : pre.length = offset := by rw [List.length_take,Nat.min_eq_left start]
  have ln : loc.length = rules.length+delta := by
    rw [List.length_drop,position]
    have same : rules.length = NativeTreeProtocol.clock inputs := V19Abort.phaseRules_length _
    omega
  have within : delta < N.rounds := by
    have bit := pivotOffset_le answer
    change 2*pivot+pivotOffset answer < 2*N.challenges
    omega
  have full : T.firstRounds n = rules.length + N.rounds + NativeTreeProtocol.clock later := by
    have grammar := (V19Abort.grammarAt K f n h (T.copies.pair n i).1 (T.copies.pair n i).2).1.1
    change V19Grid.firstClock sh = T.firstRounds n at grammar
    rw [← grammar]
    change NativeTreeProtocol.clock (firstSources sh ++ firstParents sh) = _
    change firstParents sh = prior ++ (id,N) :: later at partition
    rw [partition]
    change _ = (V19Abort.phaseRules inputs).length + _ + _
    rw [V19Abort.phaseRules_length]
    simp [NativeTreeProtocol.clock,inputs, Nat.add_assoc]
  have earlyLoc : loc.length < T.firstRounds n := by omega
  have fit : loc.length < T.copies.span n := by
    change loc.length < T.firstRounds n + 3 + T.secondRounds n+1
    omega
  have split : pre ++ loc = t := List.take_append_drop ..
  change (OwfCommit.V19Abort.next K f n t).senderOK word = _
  rw [← split,OwfCommit.V19Abort.next_copy K f n h i pre loc np fit]
  change ((fmt.next loc).senderOK word && V19Abort.openingGate (T.tree n _ _) (T.setup n) loc word) = _
  have gate : V19Abort.openingGate (T.tree n (T.copies.pair n i).1 (T.copies.pair n i).2)
      (T.setup n) loc word = true := by
    simp [V19Abort.openingGate,show loc.length ≠ T.firstRounds n+2 by omega]
  rw [gate,Bool.and_true]
  have listed (b : Bool) : ∃ tail, fmt.rules b = rules ++ V19Abort.rowRules N.challenges N.outputWidth 0 ++ tail := by
    have phases : V19Abort.phaseRules fmt.first =
        rules ++ V19Abort.rowRules N.challenges N.outputWidth 0 ++ V19Abort.phaseRules later := by
      change V19Abort.phaseRules (firstSources sh ++ firstParents sh) = _
      change firstParents sh = prior ++ (id,N) :: later at partition
      rw [partition]
      simp [rules,inputs,V19Abort.phaseRules,List.flatMap_append,List.append_assoc]
    refine ⟨V19Abort.phaseRules later ++
      [⟨fun w => w.length == fmt.outputWidth, fun w => w.length == fmt.keyWidth⟩,
        ⟨fun w => w.length == fmt.digestWidth, fun w => w.length == 1⟩] ++ fmt.remaining b, ?_⟩
    simp only [V19Abort.CopyFormat.rules,V19Abort.CopyFormat.openerPrefix,phases,List.append_assoc]
  obtain ⟨tail,listed⟩ := listed (fmt.choseSecond loc)
  unfold V19Abort.CopyFormat.next V19Abort.atExchange
  rw [ln,listed, List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rwa [V19Abort.rowRules_length])]
  have actual := row_guard N.challenges N.outputWidth 0 pivot early answer word
  cases hit : (V19Abort.rowRules N.challenges N.outputWidth 0)[delta]? with
  | none => simp [delta,hit] at actual
  | some rule => simpa only [hit,Option.getD_some,Option.map_some,Option.some.injEq,delta] using actual

end Grammar

section Measured

open V19CausalIH
variable {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (n : ℕ)

def wireState (p : Row D) : WireState C := (p.transcript,p.control,p.state)

def putMemory (memory : D.Memory) (s : WireState C) : Row D := ⟨s.1,s.2.1,s.2.2,memory⟩

theorem step_wire (j : ℕ) (word : Message) (p : Row D) (shape : Message → Bool)
    (legal : ∀ m, R.senderOK n p.transcript m = true → shape m = true) :
    V19ParentCountingLaw.step D R n j word (some p) =
      (wireExchange C (R.valid n) j (wireState D p) word shape).map
        (Option.map fun x => putMemory D p.memory x.2) := by
  simp only [V19ParentCountingLaw.step,wireExchange,wireState,PMF.map_comp]
  apply congrArg (PMF.map · ((C.send j p.transcript p.control).run p.state))
  funext out
  rcases out with _ | ⟨m,c,s⟩
  · rfl
  · by_cases guard : (R.valid n p.transcript && R.senderOK n p.transcript m) = true
    · have shaped := legal m (Bool.and_eq_true_iff.mp guard).2
      simp only [Function.comp_apply,guard,ite_true,shaped,Bool.true_and,answer]
      split <;> rfl
    · have bad (r : Message) : R.valid n (p.transcript++[(m,r)]) = false := by
        rw [PublicStop.Rule.valid_snoc]
        simp [Bool.eq_false_iff.mpr guard]
      simp only [Function.comp_apply,guard,ite_false,answer,bad,Bool.and_false,Bool.false_eq_true,Option.map_none]

private theorem drive_abort (j : ℕ) (xs : List Message) : V19ParentCountingLaw.drive D R n j xs none = PMF.pure none := by
  induction xs generalizing j with
  | nil => rfl
  | cons a xs ih => simp only [V19ParentCountingLaw.drive,V19ParentCountingLaw.step,PMF.pure_bind,ih]

private theorem bind_supported {X Y : Type} (μ : PMF X) (f g : X → PMF Y)
    (h : ∀ x ∈ μ.support, f x = g x) : μ.bind f = μ.bind g := by
  apply (PMF.bindOnSupport_eq_bind μ f).symm.trans
  refine Eq.trans ?_ (PMF.bindOnSupport_eq_bind μ g)
  apply congrArg (PMF.bindOnSupport μ)
  funext a live
  exact h a live

theorem drive_replay_from (m k pos j : ℕ) (coins : Rows m k) (s : WireState C) (memory : D.Memory)
    (atClock : s.1.length = j)
    (legal : ∀ (a : ℕ) (_ : a < m) (answer : Bool) (t : Transcript) (msg : Message),
      s.1 <+: t → t.length = j+2*a+pivotOffset answer → R.senderOK n t msg = true → pivotGuard answer msg = true) :
    V19ParentCountingLaw.drive D R n j (rowReplies pos coins) (some (putMemory D memory s)) =
      (wireReplay C (R.valid n) m k pos j coins s).map (Option.map fun x => putMemory D memory x.2) := by
  induction m generalizing pos j s with
  | zero => simp [rowReplies,V19ParentCountingLaw.drive,wireReplay,PMF.pure_map]
  | succ m ih =>
    rcases coins with ⟨row,tail⟩
    have ok₀ (msg : Message) (hs : R.senderOK n s.1 msg = true) : msg.isEmpty = true :=
      legal 0 (Nat.zero_lt_succ _) false s.1 msg ⟨[], by simp⟩ (by simpa [pivotOffset] using atClock) hs
    let p := putMemory D memory s
    change ((V19ParentCountingLaw.step D R n j (encodeRow pos row) (some p)).bind
      (V19ParentCountingLaw.drive D R n (j+1) ([] :: rowReplies (pos+1) tail))) = _
    rw [step_wire D R n j _ p List.isEmpty ok₀,PMF.bind_map]
    change ((wireExchange C (R.valid n) j s (encodeRow pos row) List.isEmpty).bind _) = _
    rw [wireReplay,PMF.map_bind]
    apply bind_supported
    intro out seen
    rcases out with _ | ⟨prompt,mid⟩
    · simp [drive_abort,PMF.pure_map]
    · have history := (OwfCommit.V19CausalIH.wireExchange_history C (R.valid n) seen).2
      have time : mid.1.length = j+1 := by simp [history,atClock]
      have ok₁ (msg : Message) (hs : R.senderOK n mid.1 msg = true) : OwfCommit.V19CausalIH.singleton msg = true :=
        legal 0 (Nat.zero_lt_succ _) true mid.1 msg ⟨_,history.symm⟩ (by simpa [pivotOffset] using time) hs
      change ((V19ParentCountingLaw.step D R n (j+1) [] (some (putMemory D memory mid))).bind
          (V19ParentCountingLaw.drive D R n (j+2) (rowReplies (pos+1) tail))) = _
      rw [step_wire D R n _ _ _ _ ok₁, PMF.bind_map, PMF.map_bind]
      change ((wireExchange C (R.valid n) (j+1) mid [] OwfCommit.V19CausalIH.singleton).bind _) = _
      apply bind_supported
      intro out done
      rcases out with _ | ⟨word,post⟩
      · simp [drive_abort,PMF.pure_map]
      · have ⟨one,trace⟩ := OwfCommit.V19CausalIH.wireExchange_history C (R.valid n) done
        have count : word.length = 1 := by simpa only [OwfCommit.V19CausalIH.singleton,beq_iff_eq] using one
        have length : post.1.length = j+2 := by simp [trace,time]
        rcases word with _ | ⟨b,rest⟩
        · simp at count
        · have empty : rest = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj count)
          subst rest
          have inner (a : ℕ) (bound : a < m) (answer : Bool) (t : Transcript) (msg : Message)
              (extendsPost : post.1 <+: t)
              (atNew : t.length = j+2+2*a+pivotOffset answer) (sent : R.senderOK n t msg = true) :
              pivotGuard answer msg = true :=
            legal (a+1) (by omega) answer t msg
              ((show s.1 <+: mid.1 from ⟨_,history.symm⟩).trans
                ((show mid.1 <+: post.1 from ⟨_,trace.symm⟩).trans extendsPost)) (by omega) sent
          change V19ParentCountingLaw.drive D R n (j+2) (rowReplies (pos+1) tail) (some (putMemory D memory post)) = _
          rw [ih (pos+1) (j+2) tail post length inner, PMF.map_comp]
          apply congrArg (fun map => (wireReplay C (R.valid n) m k (pos+1) (j+2) tail post).map map)
          funext result
          cases result <;> rfl

private theorem drive_replay (m k pos j : ℕ) (coins : Rows m k) (s : WireState C) (memory : D.Memory)
    (atClock : s.1.length = j)
    (legal : ∀ (a : ℕ) (_ : a < m) (answer : Bool) (t : Transcript) (msg : Message),
      t.length = j+2*a+pivotOffset answer → R.senderOK n t msg = true → pivotGuard answer msg = true) :
    V19ParentCountingLaw.drive D R n j (rowReplies pos coins) (some (putMemory D memory s)) =
      (wireReplay C (R.valid n) m k pos j coins s).map (Option.map fun x => putMemory D memory x.2) :=
  drive_replay_from D R n m k pos j coins s memory atClock (fun a early b t msg _ => legal a early b t msg)

/-- Read the actual triangular transcript from the completed native wire. -/
def readJob (m k pos j : ℕ) : Option (Row D) → Option (PublicTranscript m k × Row D)
  | none => none
  | some p => ((V19TreeCandidates.compress ((p.transcript.drop j).take (2*m))).bind
      (decodeFrom m k pos)).map (·,p)

private theorem read_replay (m k pos j : ℕ) (coins : Rows m k) (s : WireState C) (memory : D.Memory)
    (atClock : s.1.length = j) {τ : PublicTranscript m k} {post : WireState C}
    (live : some (τ,post) ∈ (wireReplay C (R.valid n) m k pos j coins s).support) :
    readJob D m k pos j (some (putMemory D memory post)) = some (τ,putMemory D memory post) := by
  have history := wireReplay_history C (R.valid n) live
  have localWire : (post.1.drop j).take (2*m) = exchanges pos τ := by
    rw [history,List.drop_append,atClock,Nat.sub_self,List.drop_zero]
    have empty : s.1.drop j = [] := List.drop_eq_nil_iff.mpr (by omega)
    rw [empty,List.nil_append]
    exact List.take_of_length_le ((exchanges_length pos τ).le)
  simp only [readJob,putMemory,localWire,← expand_ih, V19TreeCandidates.compress_expand,
    Option.bind_some,decodeFrom_encodeFrom,Option.map_some]

theorem drive_tagged (m k pos j : ℕ) (coins : Rows m k) (s : WireState C) (memory : D.Memory)
    (atClock : s.1.length = j)
    (legal : ∀ (a : ℕ) (_ : a < m) (answer : Bool) (t : Transcript) (msg : Message),
      s.1 <+: t → t.length = j+2*a+pivotOffset answer → R.senderOK n t msg = true → pivotGuard answer msg = true) :
    (V19ParentCountingLaw.drive D R n j (rowReplies pos coins) (some (putMemory D memory s))).map
      (readJob D m k pos j) =
      (wireReplay C (R.valid n) m k pos j coins s).map (Option.map fun x => (x.1,putMemory D memory x.2)) := by
  rw [drive_replay_from D R n m k pos j coins s memory atClock legal,PMF.map_comp]
  simp only [PMF.map]
  apply bind_supported
  intro out live
  rcases out with _ | ⟨τ,post⟩
  · rfl
  · exact congrArg PMF.pure (read_replay D R n m k pos j coins s memory atClock live)

end Measured

section Selected

open V19CausalIH

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : V19Grid.KeyWire F) (f : FunctionFamily d)
  {C : Circuit} (D : Recording C) (n : ℕ) (normal : (A K f).normal n = true)
  (i : Fin ((A K f).copies.count n)) (prior later : Jobs) (id : ℕ) (N : NodeSpec)

abbrev jobClock := src K f n normal i + clock prior
private abbrev m := N.challenges
private abbrev k := N.outputWidth

variable (partition : V19ParentJobCoins.jobs K f n normal i = prior ++ (id,N) :: later)

include partition

/-- The actual job on a fixed triangular row tape matches causal IH,
including the original sender control, measured posterior and private record. -/
theorem fixed_tape_replay (coins : Rows N.challenges N.outputWidth) (p : Row D)
    (atClock : p.transcript.length = jobClock K f n normal i prior) :
    let offset := jobClock K f n normal i prior
    (V19ParentCountingLaw.drive D (R K f) n offset (rowReplies 0 coins) (some p)).map
      (readJob D N.challenges N.outputWidth 0 offset) =
    (wireReplay C ((R K f).valid n) N.challenges N.outputWidth 0 offset coins (wireState D p)).map
      (Option.map fun x => (x.1,putMemory D p.memory x.2)) := by
  dsimp only
  have h := drive_tagged D (R K f) n N.challenges N.outputWidth 0 (jobClock K f n normal i prior)
    coins (wireState D p) p.memory atClock
  apply h
  intro a early answer t msg _ time legal
  rwa [← senderOK_at_parent K f n normal i prior later id N partition a early answer t msg time]

theorem job_wire (p : Row D) (atClock : p.transcript.length = jobClock K f n normal i prior) :
    let offset := jobClock K f n normal i prior
    (V19ParentCountingLaw.freshRows D (R K f) n N.challenges N.outputWidth 0 offset (some p)).map
      (readJob D N.challenges N.outputWidth 0 offset) =
    ((NativeIHSource.uniformRows N.outputWidth N.challenges).bind fun coins =>
      wireReplay C ((R K f).valid n) N.challenges N.outputWidth 0 offset coins (wireState D p)).map
        (Option.map fun x => (x.1,putMemory D p.memory x.2)) := by
  dsimp only
  rw [← V19ParentCountingLaw.freshRows_eq,PMF.map_bind,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext coins
  exact fixed_tape_replay K f D n normal i prior later id N partition coins p atClock

def afterJob {H : Type} (μ : PMF (Option (H × Row D))) : PMF (Option (H × (PublicTranscript N.challenges N.outputWidth × Row D))) :=
  μ.bind fun
    | none => PMF.pure none
    | some (h,p) =>
      let j := jobClock K f n normal i prior
      (V19ParentCountingLaw.freshRows D (R K f) n N.challenges N.outputWidth 0 j (some p)).map
        (fun row => (readJob D N.challenges N.outputWidth 0 j row).map (h,·))

def wireInput {H : Type} : Option (H × Row D) → Option ((H × D.Memory) × WireState C) :=
  Option.map fun (h,p) => ((h,p.memory),wireState D p)

def wireOutput {H : Type} :
    Option ((H × D.Memory) × (PublicTranscript N.challenges N.outputWidth × WireState C)) →
      Option (H × (PublicTranscript N.challenges N.outputWidth × Row D)) :=
  Option.map fun ((h,mem),τ,s) => (h,τ,putMemory D mem s)

/-- The original prefix is sampled before the node challenge. Its complete
record accompanies the two measured sends and is restored on output. -/
theorem afterJob_wire {H : Type} (μ : PMF (Option (H × Row D)))
    (atClock : ∀ h p, some (h,p) ∈ μ.support → p.transcript.length = jobClock K f n normal i prior) :
    afterJob K f D n normal i prior N μ =
      (wireAfterPrefix C ((R K f).valid n) (jobClock K f n normal i prior) N.challenges N.outputWidth 0
        (μ.map (wireInput D))).map (wireOutput D N) := by
  unfold afterJob wireAfterPrefix
  rw [PMF.bind_map,PMF.map_bind]
  apply bind_supported
  intro x seen
  rcases x with _ | ⟨h,p⟩
  · simp [wireInput,wireOutput,PMF.pure_map]
  · let j := jobClock K f n normal i prior
    have actual := job_wire K f D n normal i prior later id N partition p (atClock h p seen)
    dsimp only at actual
    change (V19ParentCountingLaw.freshRows D (R K f) n N.challenges N.outputWidth 0 j (some p)).map
        ((Option.map (h,·)) ∘ readJob D N.challenges N.outputWidth 0 j) = _
    rw [← PMF.map_comp, actual]
    simp only [wireInput,Function.comp_apply,Option.map_some,Nat.mul_zero,Nat.add_zero,rowTape_law,PMF.map_comp]
    apply congrArg (fun read => ((NativeIHSource.uniformRows N.outputWidth N.challenges).bind fun coins =>
      wireReplay C ((R K f).valid n) N.challenges N.outputWidth 0 j coins (wireState D p)).map read)
    funext out
    cases out <;> rfl

/-- Transfer the two fixed-set HNORV bounds to the native guarded parent
experiment. The set is fixed by the prefix before sampling the first row. -/
theorem hnorv_bounds {H : Type} (μ : PMF (Option (H × Row D)))
    (atClock : ∀ h p, some (h,p) ∈ μ.support → p.transcript.length = jobClock K f n normal i prior)
    (Γ : H → Finset (Bits (N.outputWidth+N.challenges))) (c : ℝ)
    (classicalIH : ClassicalFixedSet N.challenges N.outputWidth c) :
    expect (afterJob K f D n normal i prior N μ) (prefixScore fun h => meanReward (Γ h)) ≤
      expect μ (fun x => x.elim 0 fun h => hnorvMean (m := N.challenges) (k := N.outputWidth) (Γ h.1)) ∧
      ((afterJob K f D n normal i prior N μ).map (prefixTwoTest Γ)) true ≤
      expect μ (fun x => x.elim 0 fun h => hnorvTwo (m := N.challenges) (k := N.outputWidth) c (Γ h.1)) := by
  have bound := wire_hnorv_bounds C ((R K f).valid n) (jobClock K f n normal i prior)
    N.challenges N.outputWidth 0 (μ.map (wireInput D)) (fun h : H × D.Memory => Γ h.1) c classicalIH
  rw [afterJob_wire K f D n normal i prior later id N partition μ atClock]
  simp only [expect_map] at bound
  constructor
  · rw [expect_map]
    have output : (fun x => prefixScore (fun h => meanReward (Γ h)) (wireOutput D N x)) =
        prefixScore (fun h : H × D.Memory => meanReward (Γ h.1)) := by
      funext x
      cases x <;> rfl
    have input : (fun x => (wireInput D x).elim 0 fun h => hnorvMean
        (m := N.challenges) (k := N.outputWidth) (Γ h.1.1)) =
        (fun x => x.elim 0 fun h => hnorvMean (m := N.challenges) (k := N.outputWidth) (Γ h.1)) := by
      funext x
      cases x <;> rfl
    rw [output,← input]
    exact bound.1
  · rw [PMF.map_comp]
    have output : prefixTwoTest Γ ∘ wireOutput D N = prefixTwoTest (fun h : H × D.Memory => Γ h.1) := by
      funext x
      cases x <;> rfl
    have input : (fun x => (wireInput D x).elim 0 fun h => hnorvTwo
        (m := N.challenges) (k := N.outputWidth) c (Γ h.1.1)) =
        (fun x => x.elim 0 fun h => hnorvTwo (m := N.challenges) (k := N.outputWidth) c (Γ h.1)) := by
      funext x
      cases x <;> rfl
    rw [output,← input]
    exact bound.2

end Selected

section Reached

open V19CausalIH
open V19FreshParent (LeafPast Parents tape blankParents sourceRows)

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : V19Grid.KeyWire F) (f : FunctionFamily d)
  {C : Circuit} (D : Recording C) (n : ℕ) (normal : (A K f).normal n = true)
  (i : Fin ((A K f).copies.count n)) (prior later : Jobs) (id : ℕ) (N : NodeSpec)
  (choose : Predicate D (A K f) n) (active : Active (A K f) n)
  {H : Type} (context : Transcript → D.Memory → H)

private abbrev leafState (leaf : LeafPast K f n normal i) :=
  sourceRows K f D (R K f) n normal i choose active
    (tape K f n normal i leaf (blankParents K f n normal i))

private abbrev attach : Option (Row D) → Option (H × Row D) :=
  Option.map fun p => (context p.transcript p.memory,p)

/-- The physical prefix through the source instrument and preceding parent jobs. -/
def reachedPrefix : PMF (Option (H × Row D)) :=
  (PMF.uniformOfFintype (LeafPast K f n normal i)).bind fun leaf =>
    (leafState K f D n normal i choose active leaf).bind fun row =>
      ((PMF.uniformOfFintype (Parents K f n normal i)).bind fun parent =>
        V19OrderedSuffix.interval (A K f) n D (R K f) (tape K f n normal i leaf parent)
          (src K f n normal i) row (clock prior)).map (attach D context)

theorem reachedPrefix_eq
    (partition : V19ParentJobCoins.jobs K f n normal i = prior ++ (id,N) :: later) :
    reachedPrefix K f D n normal i prior choose active context =
      (PMF.uniformOfFintype (LeafPast K f n normal i)).bind fun leaf =>
        (leafState K f D n normal i choose active leaf).bind fun row =>
          (V19ParentCountingLaw.freshJobs D (R K f) n prior (src K f n normal i) row).map (attach D context) := by
  unfold reachedPrefix
  apply congrArg (PMF.bind _)
  funext leaf
  apply bind_supported
  intro row seen
  rw [V19ParentCountingLaw.native_job_prefix K f D (R K f) n normal i prior ((id,N)::later) partition leaf row]
  intro p eq
  rw [eq] at seen
  exact V19FreshParent.sourceRows_clock K f D (R K f) n normal i choose active _ seen

theorem reachedPrefix_atClock {h : H} {p : Row D}
    (seen : some (h,p) ∈ (reachedPrefix K f D n normal i prior choose active context).support) :
    p.transcript.length = jobClock K f n normal i prior := by
  unfold reachedPrefix at seen
  obtain ⟨leaf,_,seen⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  obtain ⟨row,source,seen⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  obtain ⟨out,seen,project⟩ := (PMF.mem_support_map_iff _ _ _).mp seen
  rcases out with _ | q
  · cases project
  · have eq : q = p := congrArg Prod.snd (Option.some.inj project)
    subst q
    obtain ⟨parent,_,seen⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
    apply OwfCommit.V19FreshParent.interval_clock K f D (R K f) n
      (tape K f n normal i leaf parent) (src K f n normal i) (clock prior) row ?_ seen
    intro x eq
    rw [eq] at source
    exact V19FreshParent.sourceRows_clock K f D (R K f) n normal i choose active _ source

/-- The fixed-set bounds on the original sampled prefix and scheduled parent. -/
theorem reached_hnorv_bounds
    (partition : V19ParentJobCoins.jobs K f n normal i = prior ++ (id,N) :: later)
    (Γ : H → Finset (Bits (N.outputWidth+N.challenges))) (c : ℝ)
    (classicalIH : ClassicalFixedSet N.challenges N.outputWidth c) :
    let μ := reachedPrefix K f D n normal i prior choose active context
    let draws := afterJob K f D n normal i prior N μ
    expect draws (prefixScore fun h => meanReward (Γ h)) ≤
      expect μ (fun x => x.elim 0 fun h => hnorvMean (m := N.challenges) (k := N.outputWidth) (Γ h.1)) ∧
      (draws.map (prefixTwoTest Γ)) true ≤
      expect μ (fun x => x.elim 0 fun h => hnorvTwo (m := N.challenges) (k := N.outputWidth) c (Γ h.1)) :=
  hnorv_bounds K f D n normal i prior later id N partition _
    (fun _ _ seen => reachedPrefix_atClock K f D n normal i prior choose active context seen) Γ c classicalIH

end Reached

end
end OwfCommit.V19GuardedJobIH
