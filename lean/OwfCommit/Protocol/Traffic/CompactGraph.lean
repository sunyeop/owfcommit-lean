import OwfCommit.Protocol.Traffic.CompactPrograms
import OwfCommit.Arguments.Soundness.WireSoundness

/-! Compact per-edge transcripts in the Hamiltonian-cycle protocol.
Both challenges reuse the same commitment vector and conditional private
memory; the compressed interaction samples the receiver and challenge coins. -/
namespace OwfCommit.CompactGraph
open HamiltonianProtocol GraphInteraction PrefixExecution RelationExecution ArgumentReduction CompactOpening
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

structure Player (H σ : Type) (h : ℕ) where
  send : ℕ → Edge h → (Edge h → H) → H → σ → PMF (Option (Message × σ))
  answer : ℕ → (Edge h → H) → Bool → σ → PMF (Option (Message × σ))

variable {H σ : Type} {h : ℕ} (E : Codec H) (A : Player H σ h) (P : BitProtocol) (n : ℕ)

def padded : Prover σ h where
  send j e ts t := A.send j e (E.pack ∘ ts) (E.pack t)
  answer j ts := A.answer j (E.pack ∘ ts)

def compact (B : Prover σ h) : Player H σ h where
  send j e ts t := B.send j e (E.unpack ∘ ts) (E.unpack t)
  answer j ts := B.answer j (E.unpack ∘ ts)

private theorem unpack_vector (t : Commitments h) : E.unpack ∘ (E.pack ∘ t) = t :=
  funext fun e => E.unpack_pack (t e)

@[simp] theorem padded_compact (B : Prover σ h) : padded E (compact E B) = B := by
  cases B
  simp [padded,compact,E.unpack_pack,unpack_vector]

def bits (j : ℕ) (e : Edge h) (earlier : Edge h → H) (r : Bits (P.receiverCoins n)) :
    ℕ → H → σ → PMF (Option (H × σ))
  | 0, t, s => PMF.pure (some (t,s))
  | k+1,t,s => (A.send j e earlier t s).bind fun
    | none => PMF.pure none
    | some (m,next) =>
      let old := E.unpack t
      bits j e earlier r k (E.pack (old ++ [(m,P.reply n r old m)])) next

def edges (j : ℕ) : List (Edge h) → (Edge h → H) → σ → PMF (Option ((Edge h → H) × σ))
  | [], t,s => PMF.pure (some (t,s))
  | e :: es,t,s => (PMF.uniformOfFintype (Bits (P.receiverCoins n))).bind fun r =>
    (bits E A P n j e t r (P.rounds n) (E.pack []) s).bind fun
      | none => PMF.pure none
      | some (u,next) => edges j es (Function.update t e u) next

private def encoded (p : Commitments h × σ) : (Edge h → H) × σ := (E.pack ∘ p.1,p.2)

theorem bits_wire (j : ℕ) (e : Edge h) (prior : Commitments h) (r : Bits (P.receiverCoins n))
    (k : ℕ) (t : Transcript) (s : σ) :
    bits E A P n j e (E.pack ∘ prior) r k (E.pack t) s =
      ((padded E A).bitRounds P n j e prior r k t s).map (Option.map (Prod.map E.pack id)) := by
  induction k generalizing t s with
  | zero => simp [bits,Prover.bitRounds,PMF.pure_map]
  | succ k ih =>
    simp only [bits,Prover.bitRounds,PMF.map_bind,E.unpack_pack,padded]
    apply congrArg (PMF.bind _)
    funext o
    rcases o with _ | ⟨w,next⟩
    · simp [PMF.pure_map]
    · exact ih _ _

private theorem update (prior : Commitments h) (e : Edge h) (u : Transcript) :
    Function.update (E.pack ∘ prior) e (E.pack u) = E.pack ∘ Function.update prior e u := by
  funext i
  by_cases he : i = e <;> simp [he,Function.comp_apply,Function.update]

theorem edges_wire (j : ℕ) (es : List (Edge h)) (prior : Commitments h) (s : σ) :
    edges E A P n j es (E.pack ∘ prior) s =
      ((padded E A).commitEdges P n j es prior s).map (Option.map (encoded E)) := by
  induction es generalizing prior s with
  | nil => simp [edges,Prover.commitEdges,PMF.pure_map,encoded]
  | cons e es ih =>
    rw [edges,Prover.commitEdges,PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext r
    rw [bits_wire,PMF.bind_map,PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext o
    rcases o with _ | ⟨w,next⟩
    · simp [PMF.pure_map,Function.comp_def]
    · simpa only [Function.comp_apply,Option.map_some,Prod.map_apply,id_eq,update] using ih (Function.update prior e w) next

def round (check : Commitments h → Bool → Message → Bool) (j : ℕ) (s : σ) : PMF (Option σ) :=
  (edges E A P n j (edgeOrder h) (fun _ => E.pack []) s).bind fun history =>
    (PMF.uniformOfFintype Bool).bind fun b => match history with
      | none => PMF.pure none
      | some (t,state) => (A.answer j t b state).map fun o =>
        o.bind fun (w,next) => if check (E.unpack ∘ t) b w then some next else none

theorem round_wire (check : Commitments h → Bool → Message → Bool) (j : ℕ) (s : σ) :
    round E A P n check j s = (padded E A).round P n check j s := by
  unfold round Prover.round Prover.commit
  rw [show (fun _ : Edge h => E.pack []) = E.pack ∘ (fun _ : Edge h => []) from rfl,
    edges_wire,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext history
  rcases history with _ | ⟨t,state⟩
  · rfl
  · apply congrArg (PMF.bind _)
    funext b
    simp only [Option.map_some,encoded,unpack_vector,Prover.openRound,padded]
    apply congrArg (PMF.map · _)
    funext o
    cases o <;> rfl

def execution (check : Commitments h → Bool → Message → Bool) (start : PMF σ) : Process σ :=
  ⟨start,round E A P n check⟩

theorem execution_wire (check : Commitments h → Bool → Message → Bool) (start : PMF σ) :
    execution E A P n check start = (padded E A).process P n check start := by
  unfold execution Prover.process
  rw [show round E A P n check = (padded E A).round P n check from funext fun j => funext fun s =>
    round_wire E A P n check j s]

section FalseInputs

variable {R : Relation} {Hist : ℕ → Type} (codec : ∀ n, Codec (Hist n)) (M : Machines R)

def falseRuns (V : WireChecker) : FalseRuns R where
  Program := M.Program
  generate := M.generate
  interact u Q k x G w :=
    (execution (codec k) (compact (codec k) (M.prover u Q k x G)) Q k (V Q k G)
      (M.initialMemory u k x G w)).accepted (SequentialSoundness.logSquaredRounds k)

theorem falseRuns_eq (V : WireChecker) : falseRuns codec M V = M.falseRuns V := by
  simp only [falseRuns,execution_wire,padded_compact,Machines.falseRuns,Machines.execution]

end FalseInputs
end
end OwfCommit.CompactGraph
