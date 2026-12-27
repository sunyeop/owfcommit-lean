import OwfCommit.Transcripts.Encoding.Edge

/-!
# Reconstructing public exchanges from a terminal query

Read the commitment table in the protocol's edge order, then append any
interrupted exchange and the terminal events. The query phase and the two
history fields determine the result. The reconstruction uses no witness,
random tape, private measurement index or separate transcript register.
-/
namespace OwfCommit.TranscriptBridge.Terminal
open ClassicalInteraction MatrixGuess MatrixSessionHybrid
open AdaptiveVerifierProgram (History request)
open AdaptiveVerifierQuery (Phase Query)
open CompactReceiver (ordinary)
open GuessCircuitCost (Round)
open HamiltonianProtocol (edgeOrder)
set_option maxHeartbeats 520000
set_option backward.isDefEq.respectTransparency false

variable {h k : ℕ} {M : Finset Message}

def exchanges (i : ℕ) (t : Transcript) : List Event :=
  t.map fun z => .exchange i z.1 (some z.2)

def stop : Option (ℕ × Message) → List Event
  | none => []
  | some (i,w) => [.exchange i w none]

def part (i : ℕ) (x : PublicTrace (↥M) k) : List Event :=
  exchanges i (ordinary k x).1 ++ stop ((ordinary k x).2.map fun w => (i,w))

theorem ordinary_aborted (x : PublicTrace (↥M) k) :
    (ordinary k x).2.isSome = PublicTrace.aborted x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Message × Option (↥M × PublicTrace (↥M) k) at x
    rcases x with ⟨w,_ | ⟨v,x⟩⟩
    · rfl
    · exact ih x

def row (H : History h) (i : Fin (entries h)) :=
  exchanges i.val (H.commitments ((edgeOrder h).get i))

/-- Collect the exchanges for completed edges, followed by any exchange
at which the verifier stopped. -/
def history (H : History h) :=
  (List.finRange (entries h)).flatMap (row H) ++ stop H.stopped

/-- A delivered response encodes the challenge in its first bit. An abort
during a commitment has no challenge event. An abort after all commitments
records a missing challenge before the abort. -/
def events (H : History h) (phase : Phase) : List Event :=
  history H ++ match phase with
  | .deliver w => [.challenge w.head?, .deliver w]
  | .abort => if H.stopped.isSome then [.abort] else [.challenge none,.abort]
  | _ => []

def Limited (h : ℕ) (o : Option (ℕ × Message)) : Prop :=
  ∀ i w, o = some (i,w) → i < entries h

/-- Last packet of a well-indexed round. No size restriction on raw
messages is imposed. In particular, all message contents are allowed. -/
def Final (q : Query) : Prop :=
  Limited q.round.h q.stopped ∧ (q.phase = .abort ∨ ∃ y, q.phase = .deliver y)

def read (q : Query) : List Event := events ⟨q.history,q.stopped⟩ q.phase

def raw (bytes : Message) : Option (List Event) :=
  (Query.parse bytes).map fun z => read z.1

@[simp] theorem raw_packet (q : Query) (tail : Message) :
    raw (q.encode ++ tail) = some (read q) := by simp [raw]

@[simp] theorem raw_exact (q : Query) :
    raw q.encode = some (read q) := by simpa using raw_packet q []

@[simp] theorem read_request (J : Round) (H : History J.h) (ph : Phase) :
    read (request J H ph) = events H ph := rfl

def Live (H : History h) (todo : List (Fin (entries h))) : Prop :=
  H.stopped = none ∧ (∃ past, List.finRange (entries h) = past ++ todo) ∧
    ∀ i ∈ todo, H.commitments ((edgeOrder h).get i) = []

theorem start (h : ℕ) : Live (History.start h) (List.finRange (entries h)) :=
  ⟨rfl,⟨[],rfl⟩,fun _ _ => rfl⟩

@[simp] theorem history_start (h : ℕ) : history (History.start h) = [] := by
  have e : (List.finRange (entries h)).flatMap (row (History.start h)) = [] :=
    List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
  rw [history,e]
  rfl

private theorem untouched (H : History h) {i j : Fin (entries h)}
    (p : Transcript × Option Message) (ne : j ≠ i) :
    (H.advance i p).commitments ((edgeOrder h).get j) =
      H.commitments ((edgeOrder h).get j) := by
  exact Function.update_of_ne (fun e => ne ((ProtocolCost.edgeOrder_nodup h).get_inj_iff.mp e)) _ _

/-- The status bit and saved abort information agree. Either the table
remains live for the remaining edges, or it includes the stopped edge. -/
theorem advance {H : History h} {i : Fin (entries h)} {tail : List (Fin (entries h))}
    (ok : Live H (i::tail)) (x : PublicTrace (↥M) k) :
    let U := H.advance i (ordinary k x)
    history U = history H ++ part i.val x ∧
      Limited h U.stopped ∧ U.stopped.isSome = PublicTrace.aborted x ∧
      (PublicTrace.aborted x ≠ true → Live U tail) := by
  intro U
  obtain ⟨active,⟨past,schedule⟩,blank⟩ := ok
  have nd := List.nodup_finRange (entries h)
  rw [schedule,List.nodup_append] at nd
  have same : past.flatMap (row U) = past.flatMap (row H) := by
    apply List.flatMap_congr
    intro j hj
    rw [row,row,show U = H.advance i (ordinary k x) from rfl,untouched H (ordinary k x)
      (nd.2.2 j hj i (List.mem_cons_self ..))]
  have clear (j) (hj : j ∈ tail) : U.commitments ((edgeOrder h).get j) = [] := by
    have ne : j ≠ i := by
      rintro rfl
      exact (List.nodup_cons.mp nd.2.1).1 hj
    exact (untouched H _ ne).trans (blank _ (List.mem_cons_of_mem _ hj))
  have tailEmpty : tail.flatMap (row U) = [] :=
    List.flatMap_eq_nil_iff.mpr fun j hj => by rw [row,clear j hj]; rfl
  have empty : (i::tail).flatMap (row H) = [] :=
    List.flatMap_eq_nil_iff.mpr fun j hj => by rw [row,blank j hj]; rfl
  have stopped : U.stopped = (ordinary k x).2.map (fun w => (i.val,w)) := by
    simp [U,History.advance,active]
  have flag : U.stopped.isSome = PublicTrace.aborted x := by
    rw [stopped,Option.isSome_map,ordinary_aborted]
  refine ⟨?_,?_,flag,?_⟩
  · have curr : row U i = exchanges i.val (ordinary k x).1 := by
      rw [row,show U = H.advance i (ordinary k x) from rfl,History.advance_commitment]
    simp only [history,schedule,List.flatMap_append,same,empty,List.flatMap_cons,curr,
      tailEmpty,stopped,active,stop,List.append_nil,List.append_assoc,part]
  · intro j w hj
    rw [stopped] at hj
    cases e : (ordinary k x).2 with
    | none => simp [e] at hj
    | some v =>
      simp [e] at hj
      exact hj.1 ▸ i.isLt
  · intro cont
    refine ⟨?_,⟨past ++ [i],by simpa [List.append_assoc] using schedule⟩,clear⟩
    cases st : U.stopped with
    | none => rfl
    | some v => exact (cont (flag.symm.trans (by rw [st]; rfl))).elim

end OwfCommit.TranscriptBridge.Terminal
