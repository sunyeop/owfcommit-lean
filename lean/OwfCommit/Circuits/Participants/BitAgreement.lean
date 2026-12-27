import OwfCommit.Circuits.Participants.Sender
import OwfCommit.Recording.Coverage.MarkedMass

/-!
# Equality of the bit opening scores from bounded sender queries

The test uses send indices strictly below the protocol's round count.
Replace later actions by a common aborting operation. This changes the
dependent position type, so transport the law of every executed prefix,
including all private states, receiver tapes and the absorbing failure.
Both challenge scores are then preserved under any public stopping rule.
-/

namespace OwfCommit.CircuitModel

open NativeSenderOpening PrefixExecution ProverInstruments
open SenderMachine (Query)
open NPRowCodec (encodeNat)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 460000
set_option maxRecDepth 2200

/-- This compares descriptions only where demanded by the bit game.
An arbitrary suffix is allowed on measured outcomes and basis labels. -/
structure BitAgrees (A B : Interface) (P : BitProtocol) : Prop where
  source : A.source = B.source
  sendLoad : ∀ n j t c d, j < P.rounds n →
    A.load n d (Query.send n j t c).encode = B.load n d (Query.send n j t c).encode
  sendRead : ∀ n j t c u, j < P.rounds n →
    A.read n ((Query.send n j t c).encode ++ u) = B.read n ((Query.send n j t c).encode ++ u)
  prepareLoad : ∀ n t c d,
    A.load n d (Query.prepare n t c).encode = B.load n d (Query.prepare n t c).encode
  readLoad : ∀ n t c d,
    A.load n d (Query.read n t c).encode = B.load n d (Query.read n t c).encode
  readRead : ∀ n t c u,
    A.read n ((Query.read n t c).encode ++ u) = B.read n ((Query.read n t c).encode ++ u)
  labelRead : ∀ n t c u,
    A.read n ((Query.label n t c).encode ++ u) = B.read n ((Query.label n t c).encode ++ u)

namespace BitPrefix

variable (C : Circuit) (P : BitProtocol) (n : ℕ) (live : Transcript → Bool)

def bounded : Circuit := { C with
  send := fun j t c => if j < P.rounds n then C.send j t c
    else (Port.idle C.memory).measure (fun _ => none) }

def position (p : Position C P n) : Position (bounded C P n) P n :=
  ⟨p.tape,p.transcript,p.control,p.state⟩

theorem reply_eq (p : Position C P n) :
    Option.map (position C P n) ∘ reply C P n live p =
      reply (bounded C P n) P n live (position C P n p) := by
  funext o
  rcases o with _ | ⟨m,c,ρ⟩
  · rfl
  · simp only [Function.comp_apply,reply,exchange,position]
    split <;> rfl

theorem step (j : ℕ) (hj : j < P.rounds n) (o : Option (Position C P n)) :
    ((process C P n live).advance j o).map (Option.map (position C P n)) =
      (process (bounded C P n) P n live).advance j (o.map (position C P n)) := by
  rcases o with _ | p
  · simp [Process.advance,PMF.pure_map]
  · have send : (bounded C P n).send j p.transcript p.control = C.send j p.transcript p.control :=
      ite_eq_left hj
    change (((C.send j p.transcript p.control).run p.state).map (reply C P n live p)).map _ =
      (((bounded C P n).send j p.transcript p.control).run p.state).map
        (reply (bounded C P n) P n live (position C P n p))
    rw [PMF.map_comp,reply_eq,send]

theorem run_map (j : ℕ) (hj : j ≤ P.rounds n) :
    (process (bounded C P n) P n live).run j =
      ((process C P n live).run j).map (Option.map (position C P n)) := by
  induction j with
  | zero =>
    simp only [Process.run,process,PMF.map_comp]
    rfl
  | succ j ih =>
    rw [Process.run,Process.run,ih (Nat.le_of_succ_le hj),PMF.bind_map,PMF.map_bind]
    congr 1
    funext o
    exact (step C P n live j hj o).symm

theorem terminal (o : Option (Position C P n)) :
    endTest (bounded C P n) P n (o.map (position C P n)) = endTest C P n o := by
  cases o <;> rfl

/-- Keep the receiver tape, actual transcript, private control and quantum
state together with the opening test built from that very position. -/
structure Retained (P : BitProtocol) (n : ℕ) where
  tape : Bits (P.receiverCoins n)
  transcript : Transcript
  Control : Type
  control : Control
  memory : ℕ
  state : State memory
  opening : OpeningTest

def retain (p : Position C P n) : Retained P n :=
  ⟨p.tape,p.transcript,C.Control,p.control,C.memory,p.state,localTest C P n p⟩

def law : PMF (Option (Retained P n)) :=
  (run C P n live).map (Option.map (retain C P n))

theorem law_eq : law (bounded C P n) P n live = law C P n live := by
  unfold law run
  rw [run_map C P n live (P.rounds n) le_rfl,PMF.map_comp]
  congr 1
  funext o
  cases o <;> rfl

theorem score (b : Bool) :
    OpeningMixture.score (test (bounded C P n) P n live) P n b =
      OpeningMixture.score (test C P n live) P n b := by
  rw [score_test,score_test]
  change MarkedMass.mean _ (index (bounded C P n) P n live)
      (fun o => OpeningMixture.score (endTest (bounded C P n) P n o) P n b) =
    MarkedMass.mean _ (index C P n live) (fun o => OpeningMixture.score (endTest C P n o) P n b)
  rw [MarkedMass.mean_map _ (index C P n live) _ (run_map C P n live (P.rounds n) le_rfl)]
  simp only [terminal]

end BitPrefix

namespace BitAgrees

variable {A B : Interface} {P : BitProtocol} (h : BitAgrees A B P)

include h

theorem send (n j : ℕ) (t : Transcript) (c : Message) (d : ℕ) (hj : j < P.rounds n) :
    let w := (Query.send n j t c).encode
    A.sendOn n w (A.select n d w) = B.sendOn n w (B.select n d w) := by
  have sel : A.select n d (Query.send n j t c).encode =
      B.select n d (Query.send n j t c).encode := by
    simp only [Interface.select,h.sendLoad n j t c d hj]
  dsimp only
  rw [sel]
  simp only [Interface.sendOn,Interface.result,fun u => h.sendRead n j t c u hj]

theorem prepare (n : ℕ) (t : Transcript) (c : Message) (d : ℕ) :
    A.select n d (Query.prepare n t c).encode = B.select n d (Query.prepare n t c).encode := by
  simp only [Interface.select,h.prepareLoad]

theorem read (n : ℕ) (t : Transcript) (c : Message) (d : ℕ) :
    let w := (Query.read n t c).encode
    A.readOn n w (A.select n d w) = B.readOn n w (B.select n d w) := by
  have sel : A.select n d (Query.read n t c).encode =
      B.select n d (Query.read n t c).encode := by
    simp only [Interface.select,h.readLoad]
  dsimp only
  rw [sel]
  simp only [Interface.readOn,Interface.result,h.readRead]

theorem label (n : ℕ) (t : Transcript) (c : Message) (i : ℕ) :
    A.label n t c i = B.label n t c i := by
  simp only [Interface.label,h.labelRead]

/-- The truncated circuits coincide even at parameters with zero rounds. -/
theorem bounded_eq (n : ℕ) :
    BitPrefix.bounded (A.sender n) P n = BitPrefix.bounded (B.sender n) P n := by
  have source := h.source
  rcases A with ⟨a,s,L,R,U⟩
  rcases B with ⟨b,g,M,W,V⟩
  change s = g at source
  subst g
  unfold BitPrefix.bounded Interface.sender
  congr 1
  · funext j t c
    split
    · exact h.send n j t c _ (by assumption)
    · rfl
  · funext t c
    exact congrArg (fun z => z.1.discard) (h.prepare n t c _)
  · funext t c i
    exact congrArg Prod.fst (h.label n t c i.val)
  · funext t c i
    exact congrArg Prod.snd (h.label n t c i.val)
  · funext t c
    exact h.read n t c _

/-- Agreement preserves the joint pre-opening law, including the abort
probability. The same live predicate can inspect every transcript. -/
theorem retained (n : ℕ) (live : Transcript → Bool) :
    BitPrefix.law (A.sender n) P n live = BitPrefix.law (B.sender n) P n live := by
  rw [← BitPrefix.law_eq (A.sender n),← BitPrefix.law_eq (B.sender n),h.bounded_eq n]

theorem score (n : ℕ) (live : Transcript → Bool) (b : Bool) :
    OpeningMixture.score (test (A.sender n) P n live) P n b =
      OpeningMixture.score (test (B.sender n) P n live) P n b := by
  rw [← BitPrefix.score (A.sender n),← BitPrefix.score (B.sender n),h.bounded_eq n]

theorem signedGap_live (n : ℕ) (live : Transcript → Bool) :
    (test (A.sender n) P n live).signedGap P n = (test (B.sender n) P n live).signedGap P n := by
  change OpeningMixture.score _ P n false - OpeningMixture.score _ P n true = _
  rw [h.score n live false,h.score n live true]
  rfl

theorem signedGap (n : ℕ) :
    (test (A.sender n) P n (fun _ => true)).signedGap P n =
      (test (B.sender n) P n (fun _ => true)).signedGap P n :=
  h.signedGap_live n _

end BitAgrees
end
end OwfCommit.CircuitModel
