import OwfCommit.Protocol.Traffic.CompactReceiver
import OwfCommit.Simulation.Implementation.ApproximateRepeats

/-! Run the malicious graph verifier directly on compact edge traffic. It
selects the same private instruments before and after its own challenge,
including the abort continuations. -/
namespace OwfCommit.CompactVerifier

open ClassicalInteraction HamiltonianProtocol HonestChallenge VerifiedSimulation MatrixGuess
open SequentialSoundness InstrumentComposition CompactReceiver
open private OwfCommit.TranscriptInstrument.taped OwfCommit.TranscriptInstrument.session
  OwfCommit.TranscriptInstrument.tree from OwfCommit.Quantum.TranscriptInstrument
open private OwfCommit.VerifiedSimulation.Replies.measuredTrial OwfCommit.VerifiedSimulation.Replies.measuredReply
  OwfCommit.VerifiedSimulation.Replies.permutationBranches OwfCommit.VerifiedSimulation.Replies.measuredFull
  OwfCommit.VerifiedSimulation.Replies.measuredCycle OwfCommit.VerifiedSimulation.Replies.permutationBranches_total
  from OwfCommit.Simulation.VerifiedSimulation
open private OwfCommit.HonestChallenge.Strategy.update from OwfCommit.Arguments.Graph.HonestChallenge
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

structure Step (H M : Type) (d : ℕ) where
  messages : Finset Message
  instrument : H → M → Instrument (Option (↥messages)) d

variable {H M Ω : Type} [Fintype Ω] {d : ℕ} (E : Codec H) (K : Incoming H M)

def Step.toWire (S : Step H M d) : MatrixSessionHybrid.Step d where
  messages := S.messages
  instrument t w := S.instrument (E.pack t) (K.pack (E.pack t) w)

def Step.ofWire (S : MatrixSessionHybrid.Step d) : Step H M d where
  messages := S.messages
  instrument h w := S.instrument (E.unpack h) (K.unpack h w)

@[simp] theorem Step.toWire_ofWire (S : MatrixSessionHybrid.Step d) :
    (Step.ofWire E K S).toWire E K = S := by
  cases S
  simp only [Step.toWire, Step.ofWire, E.unpack_pack, K.unpack_pack]

/-- The live edge history stores compact traffic even between interactions.
The terminal callback sees a compact successful history or the precise abort. -/
def edge (P : BitProtocol) (n : ℕ) (S : Step H M d) (b : Bool)
    (s : Bits (P.senderCoins n)) (finish : PublicLabel H M → Instrument Ω d) : ℕ → H → Instrument Ω d
  | 0, h => finish (h,none)
  | k+1, h =>
    let w := K.pack h (P.send n b s (E.unpack h))
    thenBranch (S.instrument h w) fun c => match c with
      | none => finish (h,some w)
      | some r => edge P n S b s finish k (advance E K h w r.val)

theorem taped_wire (P : BitProtocol) (n : ℕ) (S : Step H M d) (b : Bool)
    (s : Bits (P.senderCoins n)) (finish : PublicLabel H M → Instrument Ω d) (k : ℕ) (t : Transcript) :
    edge E K P n S b s finish k (E.pack t) =
      OwfCommit.TranscriptInstrument.taped P n (S.toWire E K) b s k t
        (fun u => finish (terminal E K k (E.pack t) (encode E K k t u))) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    simp only [edge, OwfCommit.TranscriptInstrument.taped, E.unpack_pack, Step.toWire]
    apply congrArg (thenBranch _)
    funext c
    rcases c with _ | r
    · rfl
    · simpa only [encode, terminal, advance_pack, Step.toWire] using ih (t ++ [(P.send n b s t,r.val)])

private theorem abort_eq {messages : Finset Message} (k : ℕ) (t : Transcript)
    (u : PublicTrace (↥messages) k) :
    (terminal E K k (E.pack t) (encode E K k t u)).2.isSome = MatrixSessionHybrid.PublicTrace.aborted u := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    change Message × Option ((↥messages) × PublicTrace (↥messages) k) at u
    rcases u with ⟨w,_ | ⟨r,rest⟩⟩
    · rfl
    · simp only [encode, terminal, advance_pack, MatrixSessionHybrid.PublicTrace.aborted, ih]

def recover {messages : Finset Message} :
    (k : ℕ) → Transcript × Option Message → Option (PublicTrace (↥messages) k)
  | 0, ([],none) => some ()
  | 0, _ => none
  | _+1, ([],none) => none
  | _+1, ([],some w) => some (w,none)
  | k+1, ((w,v)::rest,abort) =>
    if hv : v ∈ messages then (recover k (rest,abort)).map (fun tail => (w,some (⟨v,hv⟩,tail)))
    else none

@[simp] theorem recover_ordinary {messages : Finset Message} (k : ℕ) (u : PublicTrace (↥messages) k) :
    recover k (ordinary k u) = some u := by
  induction k with
  | zero => cases u; rfl
  | succ k ih =>
    change Message × Option ((↥messages) × PublicTrace (↥messages) k) at u
    rcases u with ⟨w,_ | ⟨v,rest⟩⟩
    · rfl
    · rcases v with ⟨v,hv⟩
      simp only [ordinary, recover, hv, dite_true, Prod.mk.eta, ih, Option.map_some]

@[simp] theorem recover_terminal {messages : Finset Message} (k : ℕ) (u : PublicTrace (↥messages) k) :
    recover k (decodePublic E K (terminal E K k (E.pack []) (encode E K k [] u))) = some u := by
  simp only [terminal_encode, decodePublic_code, List.nil_append, Prod.mk.eta, recover_ordinary]

structure WireLogic (H M : Type) (P : BitProtocol) (n h d : ℕ) where
  History : Type
  start : History
  step : Fin (entries h) → History → Step H M d
  advance : Fin (entries h) → History → PublicLabel H M → History
  challenge : History → Instrument (Option Bool) d
  commitments : History → Edge h → H
  deliver : History → Message → Instrument Unit d
  abortView : History → Instrument Unit d

variable {P : BitProtocol} {n h : ℕ} (W : WireLogic H M P n h d)

def WireLogic.toWire : VerifiedSimulation.WireLogic P n h d where
  pre := {
    History := W.History
    start := W.start
    step := fun i hist => (W.step i hist).toWire E K
    advance := fun i hist u => W.advance i hist (terminal E K (P.rounds n) (E.pack []) (encode E K (P.rounds n) [] u))
    challenge := W.challenge }
  commitments hist e := E.unpack (W.commitments hist e)
  deliver := W.deliver
  abortView := W.abortView

/-- The inverse reads just the completed edge transcript and the optional
last word. A malformed compact label cannot occur on a translated run. -/
def WireLogic.ofWire (A : VerifiedSimulation.WireLogic P n h d) : WireLogic H M P n h d where
  History := A.pre.History
  start := A.pre.start
  step i hist := Step.ofWire E K (A.pre.step i hist)
  advance i hist u := (recover (P.rounds n) (decodePublic E K u)).elim hist (A.pre.advance i hist)
  challenge := A.pre.challenge
  commitments hist e := E.pack (A.commitments hist e)
  deliver := A.deliver
  abortView := A.abortView

@[simp] theorem WireLogic.toWire_ofWire (A : VerifiedSimulation.WireLogic P n h d) :
    (WireLogic.ofWire E K A).toWire E K = A := by
  rcases A with ⟨⟨_,_,_,_,_⟩,_,_,_⟩
  simp only [WireLogic.toWire, WireLogic.ofWire, E.unpack_pack]
  congr 2
  · exact funext fun i => funext fun hist => Step.toWire_ofWire E K _
  · funext i hist u
    rw [recover_terminal]
    rfl

abbrev Context := W.History × Bool

def edges (bits : Fin (entries h) → Bool) (retained : Fin (entries h) → Option (Bits (P.senderCoins n)))
    (finish : Context W → Instrument Ω d) : List (Fin (entries h)) → Context W → Instrument Ω d
  | [], hist => finish hist
  | i::is, hist =>
    let next := fun u : PublicLabel H M =>
      let abort := u.2.isSome
      let after := (W.advance i hist.1 u, hist.2 || abort)
      if abort then finish after else edges bits retained finish is after
    match retained i with
      | some s => edge E K P n (W.step i hist.1) (bits i) s next (P.rounds n) (E.pack [])
      | none => mix (PMF.uniformOfFintype (Bits (P.senderCoins n))) fun s =>
          edge E K P n (W.step i hist.1) (bits i) s next (P.rounds n) (E.pack [])

theorem tree_wire (bits : Fin (entries h) → Bool)
    (retained : Fin (entries h) → Option (Bits (P.senderCoins n)))
    (finish : Context W → Instrument Ω d) (is : List (Fin (entries h))) (hist : Context W) :
    edges E K W bits retained finish is hist =
      OwfCommit.TranscriptInstrument.tree
        (fun i (hist : Context W) => (W.toWire E K).pre.step i hist.1)
        (OwfCommit.HonestChallenge.Strategy.update (W.toWire E K).pre) retained bits is hist finish := by
  induction is generalizing hist with
  | nil => rfl
  | cons i is ih =>
    rw [edges, OwfCommit.TranscriptInstrument.tree]
    unfold OwfCommit.TranscriptInstrument.session
    let upd := OwfCommit.HonestChallenge.Strategy.update (W.toWire E K).pre
    have fixed (s : Bits (P.senderCoins n)) :
        edge E K P n (W.step i hist.1) (bits i) s
          (fun u => if u.2.isSome then finish (W.advance i hist.1 u, hist.2 || u.2.isSome)
            else edges E K W bits retained finish is (W.advance i hist.1 u, hist.2 || u.2.isSome))
          (P.rounds n) (E.pack []) =
        OwfCommit.TranscriptInstrument.taped P n ((W.toWire E K).pre.step i hist.1) (bits i) s (P.rounds n) []
          (fun u => if MatrixSessionHybrid.PublicTrace.aborted u then finish (upd i hist u)
            else OwfCommit.TranscriptInstrument.tree (fun i (hist : Context W) => (W.toWire E K).pre.step i hist.1)
              upd retained bits is (upd i hist u) finish) := by
      rw [taped_wire]
      apply congrArg (OwfCommit.TranscriptInstrument.taped P n _ (bits i) s (P.rounds n) [])
      funext u
      rw [abort_eq, ← ih]
      rfl
    cases r : retained i with
    | some s => exact fixed s
    | none => exact congrArg (mix (PMF.uniformOfFintype (Bits (P.senderCoins n)))) (funext fixed)

def trial (guess : Option (Relabeling h)) (C : Cycle h) (tapes : CycleTapes P n C)
    (G : Graph h) (publicGraph : Graph h) : Instrument Bool d :=
  edges E K W (fun i => G ((edgeOrder h).get i))
    (fun i => let e := (edgeOrder h).get i; if he : e ∈ C then some (tapes ⟨e,he⟩) else none)
    (OwfCommit.VerifiedSimulation.Replies.measuredReply ((W.toWire E K).replies publicGraph) guess C tapes)
    (List.finRange (entries h)) (W.start,false)

theorem trial_wire (guess : Option (Relabeling h)) (C : Cycle h) (tapes : CycleTapes P n C)
    (G : Graph h) (publicGraph : Graph h) : trial E K W guess C tapes G publicGraph =
      OwfCommit.VerifiedSimulation.Replies.measuredTrial ((W.toWire E K).replies publicGraph) guess C tapes G := by
  rw [trial, tree_wire]
  rfl

/-- Hold one permutation fixed for both complementary challenge branches. -/
def branches (G : Graph h) (C : Cycle h) (π : Relabeling h) (b : Bool) : Instrument Bool d :=
  mix (PMF.uniformOfFintype (TapeVector P n h)) fun tapes =>
    if b then trial E K W none (relabelCycle π C) (fun e => tapes e.val) (relabelGraph π G) G
    else trial E K W (some π) Finset.univ (fun e => tapes e.val) (relabelGraph π G) G

theorem branches_wire (G : Graph h) (C : Cycle h) (π : Relabeling h) (b : Bool) :
    branches E K W G C π b =
      OwfCommit.VerifiedSimulation.Replies.permutationBranches ((W.toWire E K).replies G) G C π b := by
  cases b <;> simp only [branches, OwfCommit.VerifiedSimulation.Replies.permutationBranches,
    OwfCommit.VerifiedSimulation.Replies.measuredFull, OwfCommit.VerifiedSimulation.Replies.measuredCycle,
    Bool.false_eq_true, ite_false, ite_true, trial_wire] <;> rfl

def honestRound (G : Graph h) (C : Cycle h) (valid : IsCycle C) (contained : Contains G C) : Instrument Unit d :=
  mix (PermutationDecoder.fromBits h n) fun π =>
    InstrumentCollection.collect (branches E K W G C π) (fun _ => true) (by
      simp_rw [branches_wire]
      exact OwfCommit.VerifiedSimulation.Replies.permutationBranches_total ((W.toWire E K).replies G)
        G C valid contained π)

private theorem collect_congr (f g : Bool → Instrument Bool d) (eq : f = g)
    (hf : ∀ ρ : MatrixSessionHybrid.Density d 1, (∑ b, (f b).branch true ρ.matrix).trace = 1)
    (hg : ∀ ρ : MatrixSessionHybrid.Density d 1, (∑ b, (g b).branch true ρ.matrix).trace = 1) :
    InstrumentCollection.collect f (fun _ => true) hf = InstrumentCollection.collect g (fun _ => true) hg := by
  subst g
  rfl

theorem honestRound_wire (G : Graph h) (C : Cycle h) (valid : IsCycle C) (contained : Contains G C) :
    honestRound E K W G C valid contained =
      ((W.toWire E K).replies G).sampledHonestInstrument G C valid contained := by
  unfold honestRound VerifiedSimulation.Replies.sampledHonestInstrument
  apply congrArg (mix (PermutationDecoder.fromBits h n))
  funext π
  unfold VerifiedSimulation.Replies.honestAtPermutation
  exact collect_congr _ _ (funext (branches_wire E K W G C π)) _ _

structure Programs (H M : ℕ → Type) where
  Verifier : Type
  round : Verifier → (P : BitProtocol) → (n h : ℕ) → Graph h → (d : ℕ) →
    Fin (logSquaredRounds n) → WireLogic (H n) (M n) P n h d

section Repeated

variable {Hs Ms : ℕ → Type} (F : ∀ n, Codec (Hs n)) (L : ∀ n, Incoming (Hs n) (Ms n))
  (A : Programs Hs Ms)

def Programs.toWire : NativePrograms where
  Verifier := A.Verifier
  round V P n h G d i := (A.round V P n h G d i).toWire (F n) (L n)

def Programs.ofWire (B : NativePrograms) : Programs Hs Ms where
  Verifier := B.Verifier
  round V P n h G d i := WireLogic.ofWire (F n) (L n) (B.round V P n h G d i)

@[simp] theorem Programs.toWire_ofWire (B : NativePrograms) :
    (Programs.ofWire F L B).toWire F L = B := by
  cases B
  simp only [Programs.ofWire, Programs.toWire, WireLogic.toWire_ofWire]

def Programs.realRound (V : A.Verifier) (P : BitProtocol) (n h : ℕ) (G : Graph h) (C : Cycle h)
    (d : ℕ) (i : Fin (logSquaredRounds n)) : Instrument Unit d := by
  letI : Decidable (Contains G C) := by unfold Contains; infer_instance
  exact if valid : IsCycle C ∧ Contains G C then
    honestRound (F n) (L n) (A.round V P n h G d i) G C valid.1 valid.2
  else SequentialVerifier.identity d

theorem realRound_wire (V : A.Verifier) (P : BitProtocol) (n h : ℕ) (G : Graph h) (C : Cycle h)
    (d : ℕ) (i : Fin (logSquaredRounds n)) : A.realRound F L V P n h G C d i =
      SampledHonest.realRound (A.toWire F L) V P n h G C d i := by
  unfold Programs.realRound SampledHonest.realRound
  split <;> rename_i valid
  · exact honestRound_wire (F n) (L n) (A.round V P n h G d i) G C valid.1 valid.2
  · rfl

private theorem realRounds_eq : A.realRound F L = SampledHonest.realRound (A.toWire F L) := by
  funext V P n h G C d i
  exact realRound_wire F L A V P n h G C d i

def Programs.withSimulator (D : (A.toWire F L).FaithfulDilation) : VerifiedSimulation.Programs :=
  { SampledHonest.programsWith (A.toWire F L) D with realRound := A.realRound F L }

theorem programs_wire (D : (A.toWire F L).FaithfulDilation) : A.withSimulator F L D =
    SampledHonest.programsWith (A.toWire F L) D := by
  simp [Programs.withSimulator, SampledHonest.programsWith, realRounds_eq]

/-- Equality of the repeated real cq views, with the same original joint
private state and reference. The simulator arm is inherited unchanged. -/
theorem repeated_views (D : (A.toWire F L).FaithfulDilation) (V : A.Verifier) (P : BitProtocol)
    (n : ℕ) (X : VerifierSimulation.TrueInput) :
    (A.withSimulator F L D).schedule.model.views P V V n X =
      (SampledHonest.programsWith (A.toWire F L) D).schedule.model.views P V V n X := by
  unfold Programs.withSimulator
  rw [realRounds_eq]
  rfl

theorem secureWith {B : SenderSemantics} {P : BitProtocol} (hide : StatisticallyHiding B.execution P)
    {J R} (reduction : ArgumentReduction.WitnessPreservingReduction J R) (D : (A.toWire F L).FaithfulDilation) :
    SourceSimulator.SecureWith (R := R) (CompiledViews.model reduction (A.withSimulator F L D).schedule.model)
      P (A.withSimulator F L D).compile := by
  rw [programs_wire]
  exact SourceSimulator.of_graph reduction _ (SampledHonest.compiled_secure (A.toWire F L) D hide)

/-- Run the same approximate simulator alongside the actual compact real
program, with the two channels acting on the same joint input. -/
def Programs.approxSchedule (rounds : SZKApproximateRepeats.RoundFamily (A.toWire F L)) :
    SequentialVerifier.Schedule where
  Verifier := A.Verifier
  Simulator := A.Verifier
  compile := id
  real := A.realRound F L
  simulated := rounds

theorem approxSchedule_wire (rounds : SZKApproximateRepeats.RoundFamily (A.toWire F L)) :
    A.approxSchedule F L rounds = SZKApproximateRepeats.schedule (A.toWire F L) rounds := by
  unfold Programs.approxSchedule
  rw [realRounds_eq]
  rfl

theorem approxSecureWith {B : SenderSemantics} {P : BitProtocol}
    {J R} (reduction : ArgumentReduction.WitnessPreservingReduction J R)
    (D : (A.toWire F L).FaithfulDilation) (rounds : SZKApproximateRepeats.RoundFamily (A.toWire F L))
    (hide : StatisticallyHiding B.execution P)
    (guarantee : SZKApproximateRepeats.Guarantee (A.toWire F L) D rounds P) :
    SourceSimulator.SecureWith (R := R) (CompiledViews.model reduction (A.approxSchedule F L rounds).model) P id := by
  change SourceSimulator.SecureWith (R := R) (CompiledViews.model reduction (A.approxSchedule F L rounds).model)
    P (A.approxSchedule F L rounds).compile
  rw [approxSchedule_wire]
  exact SZKApproximateRepeats.relation_secure (A.toWire F L) D rounds P reduction hide guarantee

end Repeated

end
end OwfCommit.CompactVerifier
