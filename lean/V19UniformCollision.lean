import V19HeavyParentInstrument
import V19OrderedCollision

/-! A typed finite-instrument compiler for the native pre-key recording cut.
Classical reports carry the wire and recorder memory. The interpreter threads
the quantum register separately, including across the external key boundary. -/
namespace OwfCommit.V19UniformCollision

open NativeSenderOpening TwoPhaseCommitment PrefixExecution ProverInstruments
open V19PrivateStopping V19KeyInjection V19HeavyParentInstrument
open scoped Classical
noncomputable section

variable {C : Circuit} (D : Recording C)

/-- Classical control stored separately from the sender register. -/
structure RowLabel where
  transcript : Transcript
  control : C.Control
  memory : D.Memory

/-- The mask packet is immutable once the native send has occurred. -/
structure Packet where
  digest : Message
  control : C.Control
  memory : D.Memory

/-- A first-stage handoff contains the actual emitted packet. -/
structure SavedLabel where
  transcript : Transcript
  packet : Packet D

def restoreRow (s : State C.memory) (p : RowLabel D) : Row D :=
  ⟨p.transcript,p.control,s,p.memory⟩

def restorePacket (s : State C.memory) (p : Packet D) : Emission D :=
  ⟨p.digest,p.control,s,p.memory⟩

def restoreSaved (s : State C.memory) (p : SavedLabel D) : V19OrderedArrival.Saved D :=
  ⟨p.transcript,restorePacket D s p.packet⟩

def observe {α β : Type} (restore : State C.memory → α → β)
    (out : Option α × State C.memory) : Option β := out.1.map (restore out.2)

/-- The native action is executed on the real register, with its finite Kraus
label kept by the interpreter until decoding. -/
private theorem run_observe_bind {α β γ δ : Type} (P : Program (Option α) C.memory)
    (ρ : State C.memory) (next : Option α → Program (Option β) C.memory)
    (label : State C.memory → α → γ) (restore : State C.memory → β → δ)
    (K : Option γ → PMF (Option δ))
    (sound : ∀ x s, (((next x).run s).map (observe restore)) = K (x.map (label s))) :
    (((P.continueWith next).run ρ).map (observe restore)) =
      ((P.run ρ).map (observe label)).bind K := by
  rw [Program.run_continueWith, PMF.map_bind, PMF.bind_map]
  simp only [Function.comp_def, observe, sound]

private theorem run_send_observe {α : Type} (action : Action α C.memory) (ρ : State C.memory) :
    ((Program.send action).run ρ).map
      (observe (fun s (m,c) => (m,c,s))) = action.run ρ := Program.run_send action ρ

private def routeWith {α β : Type} (P : Program α C.memory) (route : α → β) : Program β C.memory :=
  P.continueWith fun x => Program.pure (route x) _

private theorem run_routeWith {α β : Type} (P : Program α C.memory) (route : α → β)
    (ρ : State C.memory) : (routeWith P route).run ρ = (P.run ρ).map (fun out => (route out.1,out.2)) := by
  rw [routeWith,Program.run_continueWith]
  simp only [Program.run_pure, PMF.map]
  rfl

private theorem observed_routeWith {α β γ δ : Type} (P : Program (Option α) C.memory)
    (route : α → β) (label : State C.memory → α → γ) (restore : State C.memory → β → δ)
    (read : γ → δ) (h : ∀ s x, restore s (route x) = read (label s x)) (ρ : State C.memory) :
    ((routeWith P (Option.map route)).run ρ).map (observe restore) =
      ((P.run ρ).map (observe label)).map (Option.map read) := by
  rw [run_routeWith,PMF.map_comp,PMF.map_comp]
  congr 1
  funext out
  simp only [observe,Function.comp_def,Option.map_map, h]

def emitBeforeCode (j : ℕ) (p : RowLabel D) : Program (Option (Packet D)) C.memory :=
  (Program.send (D.capture j p.transcript p.control p.memory)).continueWith fun
    | none => Program.pure none _
    | some (_,mem) =>
      routeWith (Program.send (C.send j p.transcript p.control))
        (Option.map fun (m,c) => ⟨m,c,mem⟩)

theorem emitBefore_law (j : ℕ) (p : RowLabel D) (ρ : State C.memory) :
    ((emitBeforeCode D j p).run ρ).map (observe (restorePacket D)) =
      emitBefore D j (restoreRow D ρ p) := by
  unfold emitBeforeCode emitBefore
  rw [run_observe_bind _ _ _ (fun s (m,mem) => (m,mem,s)) _ _]
  · rw [run_send_observe]
    rfl
  · intro out s
    rcases out with _ | ⟨m,mem⟩
    · simp only [Program.run_pure,PMF.pure_map]; rfl
    · change ((routeWith (Program.send (C.send j p.transcript p.control))
        (Option.map (fun (m,c) => (⟨m,c,mem⟩ : Packet D)))).run s).map (observe (restorePacket D)) = _
      rw [observed_routeWith _ _ (fun s (m,c) => (m,c,s)) _
          (fun (m,c,s) => ⟨m,c,s,mem⟩) (by intros; rfl),run_send_observe]
      rfl

def emitCode (j : ℕ) (p : RowLabel D) : Program (Option (Packet D)) C.memory :=
  match D.postSend with
  | none => emitBeforeCode D j p
  | some post => (emitBeforeCode D j p).continueWith fun
      | none => Program.pure none _
      | some e =>
        routeWith (Program.send (post j p.transcript e.digest e.control e.memory))
          (Option.map fun (_,mem) => ⟨e.digest,e.control,mem⟩)

theorem emit_law (j : ℕ) (p : RowLabel D) (ρ : State C.memory) :
    ((emitCode D j p).run ρ).map (observe (restorePacket D)) = emit D j (restoreRow D ρ p) := by
  unfold emitCode emit
  cases h : D.postSend with
  | none => exact emitBefore_law D j p ρ
  | some post =>
    rw [run_observe_bind _ _ _ (restorePacket D) _ (afterEmission D j (restoreRow D ρ p) post),
      emitBefore_law]
    intro out s
    rcases out with _ | e
    · simp only [Program.run_pure,PMF.pure_map]; rfl
    · change ((routeWith (Program.send (post j p.transcript e.digest e.control e.memory))
        (Option.map (fun (_,mem) => (⟨e.digest,e.control,mem⟩ : Packet D)))).run s).map
        (observe (restorePacket D)) = _
      rw [observed_routeWith _ _
        (fun s (m,c) => (m,c,s)) _ (fun (_,m,s) => ⟨e.digest,e.control,s,m⟩)
        (by intros; rfl),run_send_observe]
      rfl

variable (A : Schedule) (n : ℕ) (R : PublicStop.Rule)

private def replyTo (tape : Tape A n) (t : Transcript) (e : Packet D) : Option (RowLabel D) :=
  let t' := t ++ [(e.digest,wire A n R tape t e.digest)]
  if R.valid n t' then some ⟨t',e.control,e.memory⟩ else none

private theorem reply_law (tape : Tape A n) (t : Transcript) (e : Packet D) (s : State C.memory) :
    (replyTo D A n R tape t e).map (restoreRow D s) =
      answer D n R t (restorePacket D s e) (wire A n R tape t e.digest) := by
  by_cases h : R.valid n (t ++ [(e.digest,wire A n R tape t e.digest)]) = true <;>
    simp [replyTo,answer,restorePacket,restoreRow,h]

variable (choose : Predicate D A n) (active : Active A n)

private def routeStep (tape : Tape A n) (j : ℕ) (p : RowLabel D) : Option (Packet D) → Option (RowLabel D)
  | none => none
  | some e =>
    let r := wire A n R tape p.transcript e.digest
    let permitted := match scheduled A n j with
      | none => true
      | some i => if active i then
          match r with
          | [b] => b != choose i p.transcript e.digest e.memory
          | _ => false
        else true
    if permitted then replyTo D A n R tape p.transcript e else none

private theorem routeStep_law (tape : Tape A n) (j : ℕ) (p : RowLabel D)
    (out : Option (Packet D)) (s ρ : State C.memory) :
    (routeStep D A n R choose active tape j p out).map (restoreRow D s) =
      keep D (next D A n R choose tape j (restoreRow D ρ p)
        (out.map (restorePacket D s)) active) := by
  cases out with
  | none => rfl
  | some e =>
    let r := wire A n R tape p.transcript e.digest
    let b := gate D A n choose j p.transcript (restorePacket D s e) r active
    let q := answer D n R p.transcript (restorePacket D s e) r
    change (if b then replyTo D A n R tape p.transcript e else none).map (restoreRow D s) =
      keep D (q.map (fun row => (row,b)))
    cases b
    · cases q <;> simp [keep]
    · rw [ite_eq_left rfl,reply_law]
      change q = keep D (q.map (fun row => (row,true)))
      cases q <;> rfl

private def stepCode (tape : Tape A n) (j : ℕ) : Option (RowLabel D) → Program (Option (RowLabel D)) C.memory
  | none => Program.pure none _
  | some p => routeWith (emitCode D j p) (routeStep D A n R choose active tape j p)

private theorem step_law (tape : Tape A n) (j : ℕ) (p : Option (RowLabel D)) (ρ : State C.memory) :
    ((stepCode D A n R choose active tape j p).run ρ).map (observe (restoreRow D)) =
      (pruned D A n R choose tape active).advance j (p.map (restoreRow D ρ)) := by
  cases p with
  | none => simp only [stepCode,Program.run_pure,PMF.pure_map]; rfl
  | some p =>
    change ((routeWith (emitCode D j p) (routeStep D A n R choose active tape j p)).run ρ).map _ =
      (emit D j (restoreRow D ρ p)).map _
    rw [run_routeWith,← emit_law D j p ρ,PMF.map_comp,PMF.map_comp]
    congr 1
    funext out
    exact routeStep_law D A n R choose active tape j p out.1 out.2 ρ

/-- Only classical metadata is available for adaptive branch selection. -/
def prefixCode (tape : Tape A n) : ℕ → Program (Option (RowLabel D)) C.memory
  | 0 => Program.pure (some ⟨[],C.control,D.initial⟩) _
  | j+1 => (prefixCode tape j).continueWith (stepCode D A n R choose active tape j)

theorem prefix_law (tape : Tape A n) (j : ℕ) :
    ((prefixCode D A n R choose active tape j).run C.initial).map (observe (restoreRow D)) =
      (pruned D A n R choose tape active).run j := by
  induction j with
  | zero => simp only [prefixCode,Program.run_pure,PMF.pure_map,Process.run,pruned]; rfl
  | succ j ih =>
    rw [prefixCode,Process.run,run_observe_bind _ _ _ (restoreRow D) _ _,ih]
    exact fun x s => step_law D A n R choose active tape j x s

private def maskCode (j : ℕ) : Option (RowLabel D) → Program (Option (SavedLabel D)) C.memory
  | none => Program.pure none _
  | some p => routeWith (emitCode D j p) (Option.map fun e => ⟨p.transcript,e⟩)

private theorem mask_law (j : ℕ) (out : Option (RowLabel D)) (ρ : State C.memory) :
    ((maskCode D j out).run ρ).map (observe (restoreSaved D)) =
      V19OrderedArrival.emission D j (out.map (restoreRow D ρ)) := by
  cases out with
  | none => simp only [maskCode,Program.run_pure,PMF.pure_map]; rfl
  | some p =>
    change ((routeWith (emitCode D j p) (Option.map fun e => (⟨p.transcript,e⟩ : SavedLabel D))).run ρ).map _ =
      (emit D j (restoreRow D ρ p)).map _
    rw [observed_routeWith _ _ (restorePacket D) _ (fun e => ⟨p.transcript,e⟩) (by intros; rfl),emit_law]
    rfl

/-- Prepare the actual mask and stop before the external key. The only tape
input consists of the other coins; the selected key field is a placeholder. -/
def prepare (i : Fin (A.copies.count n)) (z : Rest A n i) : Program (Option (SavedLabel D)) C.memory :=
  let j := V19PreKeyExecution.boundary A n i
  (prefixCode D A n R choose active (inject A n i (fun _ => false) z) j).continueWith (maskCode D j)

theorem prepare_law (i : Fin (A.copies.count n)) (z : Rest A n i) :
    ((prepare D A n R choose active i z).run C.initial).map (observe (restoreSaved D)) =
      (V19PendingPrefix.pendingBefore D A n R choose i z active).bind
        (V19OrderedArrival.emission D (V19PreKeyExecution.boundary A n i)) := by
  unfold prepare V19PendingPrefix.pendingBefore
  rw [run_observe_bind _ _ _ (restoreRow D) _ _,prefix_law]
  exact fun x s => mask_law D _ x s

/-- The second-stage first step gives the key reply to the already emitted
mask. It only updates classical control and keeps the same live register. -/
def resume (i : Fin (A.copies.count n)) (key : Bits (A.setup n).keyWidth) (z : Rest A n i)
    (saved : Option (SavedLabel D)) : Program (Option (RowLabel D)) C.memory :=
  Program.pure (saved.bind fun m => replyTo D A n R (inject A n i key z) m.transcript m.packet) _

theorem resume_law (i : Fin (A.copies.count n)) (key : Bits (A.setup n).keyWidth) (z : Rest A n i)
    (saved : Option (SavedLabel D)) (ρ : State C.memory) :
    ((resume D A n R i key z saved).run ρ).map (observe (restoreRow D)) =
      PMF.pure (V19OrderedArrival.complete D A n R (inject A n i key z) (saved.map (restoreSaved D ρ))) := by
  rcases saved with _ | m
  · simp only [resume,Program.run_pure,PMF.pure_map]; rfl
  · simp only [resume,Program.run_pure,PMF.pure_map]
    exact congrArg PMF.pure (reply_law D A n R (inject A n i key z) m.transcript m.packet ρ)

/-- Even the full physical packet and posterior in the first stage are
independent of the external key that will later be received. -/
theorem prepare_before_key (normal : A.normal n = true) (i : Fin (A.copies.count n))
    (key : Bits (A.setup n).keyWidth) (z : Rest A n i) :
    ((prepare D A n R choose active i z).run C.initial).map (observe (restoreSaved D)) =
      ((pruned D A n R choose (inject A n i key z) active).run (V19PreKeyExecution.boundary A n i)).bind
        (V19OrderedArrival.emission D (V19PreKeyExecution.boundary A n i)) := by
  rw [prepare_law,V19PendingPrefix.pendingBefore]
  rw [V19PendingPrefix.run_before_key D A n R choose active normal i (fun _ => false) key z _ le_rfl]

section FairTapes

def fairBits (d w : ℕ) : Program (Bits w) d :=
  Program.draw (PMF.uniformOfFintype (Bits w)) d

private theorem marginal_rest (i : Fin (A.copies.count n)) :
    (PMF.uniformOfFintype (Tape A n)).map (fun t => (layout A n i t).2) =
      PMF.uniformOfFintype (Rest A n i) := by
  have pair : (PMF.uniformOfFintype (Tape A n)).map (layout A n i) =
      PMF.uniformOfFintype (Bits (A.setup n).keyWidth × Rest A n i) := PermutationDecoder.map_uniform _
  rw [← show Prod.snd ∘ layout A n i = (fun t => (layout A n i t).2) from rfl,
    ← PMF.map_comp,pair,NativeTape.Reader.uniform_pair,PMF.map_bind]
  simp only [PMF.map_comp,Function.comp_def,PMF.bind_const]
  exact PMF.map_id _

/-- Sample the other receiver coins by decoding a fair bit tape. The
discarded field is local randomness and never queries the challenger. -/
def localCoins (d : ℕ) (i : Fin (A.copies.count n)) : Program (Rest A n i) d :=
  (fairBits d (A.copies.receiverCoins n)).continueWith fun t => Program.pure ((layout A n i t).2) d

theorem localCoins_law (i : Fin (A.copies.count n)) {d : ℕ} (ρ : State d) :
    (localCoins A n d i).run ρ = (PMF.uniformOfFintype (Rest A n i)).map (·,ρ) := by
  rw [localCoins,Program.run_continueWith,fairBits,Program.run_draw,PMF.bind_map]
  simp only [Function.comp_def,Program.run_pure]
  rw [← marginal_rest A n i,PMF.map_comp]
  rfl

def slotCoins (d w : ℕ) : Program (Fin (2^w)) d :=
  (fairBits d w).continueWith fun t => Program.pure (PermutationDecoder.binary w t) d

theorem slotCoins_law (w : ℕ) {d : ℕ} (ρ : State d) :
    (slotCoins d w).run ρ = (PMF.uniformOfFintype (Fin (2^w))).map (·,ρ) := by
  rw [slotCoins,Program.run_continueWith,fairBits,Program.run_draw,PMF.bind_map]
  simp only [Function.comp_def,Program.run_pure]
  rw [← PermutationDecoder.map_uniform (PermutationDecoder.binary w),PMF.map_comp]
  rfl

end FairTapes

section NativeCopy

open V19PublicKey
open private OwfCommit.V19OrderedCollision.save OwfCommit.V19OrderedCollision.entry from V19OrderedCollision

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
private abbrev S := V19Grid.schedule I.wire f
variable (i : Fin ((S I f).copies.count n)) (w : ℕ)

abbrev CopyMemory := Rest (S I f) n i × Option (SavedLabel D) × Fin (2^w)

def restoreCopy (ρ : State C.memory) (m : CopyMemory D n I f i w) :
    V19OrderedCollision.Memory I f D n i (2^w) :=
  (m.1,m.2.1.map (restoreSaved D ρ),m.2.2)

variable (chooseCopy : Predicate D (S I f) n) (activeCopy : Active (S I f) n)
  (slots : D.Memory → Fin ((S I f).copies.count n) → V19RecordedRun.Slots F n (2^w))
  (dummy : Bits (F.width n))

/-- The target and the retained posterior are prepared from the same
mask packet. A fair slot draw follows the actual mask emission. -/
def copyFirst : Program (Bits (F.width n) × CopyMemory D n I f i w) C.memory :=
  (localCoins (S I f) n C.memory i).continueWith fun z =>
    (prepare D (S I f) n R chooseCopy activeCopy i z).continueWith fun saved =>
      (slotCoins C.memory w).continueWith fun l =>
        Program.pure ((saved.bind (fun m => slots m.packet.memory i l)).getD dummy,z,saved,l) _

theorem copyFirst_law :
    ((copyFirst D n R I f i w chooseCopy activeCopy slots dummy).run C.initial).map
      (fun out => (out.1.1,restoreCopy D n I f i w out.2 out.1.2)) =
      V19OrderedCollision.first I f D R n i chooseCopy activeCopy slots dummy := by
  unfold copyFirst V19OrderedCollision.first OwfCommit.V19OrderedCollision.save
  rw [Program.run_continueWith,localCoins_law,PMF.map_bind,PMF.bind_map]
  simp only [Function.comp_def]
  apply congrArg ((PMF.uniformOfFintype (Rest (S I f) n i)).bind)
  funext z
  rw [Program.run_continueWith,PMF.map_bind,← PMF.bind_bind,
    ← prepare_law D (S I f) n R chooseCopy activeCopy i z,
    PMF.bind_map]
  apply congrArg (((prepare D (S I f) n R chooseCopy activeCopy i z).run C.initial).bind)
  funext out
  rcases out with ⟨saved,ρ⟩
  rw [Program.run_continueWith,slotCoins_law,PMF.bind_map,PMF.map_bind]
  simp only [Function.comp_def,Program.run_pure,PMF.map]
  congr 1
  funext l
  rw [PMF.pure_bind]
  cases saved <;> rfl

end NativeCopy

section NativeSuffix

open V19BranchExecution V19FirstHitContinuation
open V19RecordedFirstHit (search advance senderPosition)
open private OwfCommit.V19OrderedArrival.finish from V19OrderedArrival

private def restorePosition (tape : Tape A n) (s : State C.memory) (p : RowLabel D) :
    Native (C := C) A n R := ⟨tape,p.transcript,p.control,s⟩

private def arrivalRoute (tape : Tape A n) (i : Fin (A.copies.count n))
    (p : RowLabel D) : Option (Packet D) → Option (RowLabel D)
  | none => none
  | some e =>
    if active i then
      match wire A n R tape p.transcript e.digest with
      | [b] => if b = choose i p.transcript e.digest e.memory then
          replyTo D A n R tape p.transcript e else none
      | _ => none
    else none

private theorem arrivalRoute_law (tape : Tape A n) (i : Fin (A.copies.count n)) (p : RowLabel D)
    (e : Option (Packet D)) (s ρ : State C.memory) :
    (arrivalRoute D A n R choose active tape i p e).map (restorePosition D A n R tape s) =
      (project D A n R tape i (search D A n R choose tape (answerAt A n i)
        (restoreRow D ρ p) active (e.map (restorePacket D s)))).bind Prod.snd := by
  cases e with
  | none => rfl
  | some e =>
    let r := wire A n R tape p.transcript e.digest
    let q := replyTo D A n R tape p.transcript e
    have hq := reply_law D A n R tape p.transcript e s
    change q.map (restoreRow D s) = answer D n R p.transcript (restorePacket D s e) r at hq
    simp only [arrivalRoute,Option.map_some,search]
    dsimp only [restoreRow,restorePacket] at hq ⊢
    rw [← hq,scheduled_answer]
    clear hq
    change ((if active i then match wire A n R tape p.transcript e.digest with
      | [b] => if b = choose i p.transcript e.digest e.memory then q else none
      | _ => none else none).map (restorePosition D A n R tape s)) = _
    generalize wire A n R tape p.transcript e.digest = packet
    by_cases live : active i = true
    · simp only [live,ite_true]
      cases packet with
      | nil => cases q <;> rfl
      | cons b t =>
        cases t with
        | nil => by_cases matchBit : b = choose i p.transcript e.digest e.memory <;>
            cases q <;> simp [matchBit,project,V19RecordedFirstHit.atCopy,senderPosition,Option.filter,restorePosition,restoreRow]
        | cons c t => cases q <;> rfl
    · cases q <;> simp [live,project,V19RecordedFirstHit.atCopy]

def arriveCode (tape : Tape A n) (i : Fin (A.copies.count n)) :
    Option (RowLabel D) → Program (Option (RowLabel D)) C.memory
  | none => Program.pure none _
  | some p => routeWith (emitCode D (answerAt A n i) p) (arrivalRoute D A n R choose active tape i p)

theorem arrive_law (tape : Tape A n) (i : Fin (A.copies.count n)) (p : Option (RowLabel D))
    (ρ : State C.memory) :
    ((arriveCode D A n R choose active tape i p).run ρ).map (observe (restorePosition D A n R tape)) =
      (arrival D A n R choose tape i active (p.map (restoreRow D ρ))).map (fun hit => hit.bind Prod.snd) := by
  cases p with
  | none => simp only [arriveCode,Program.run_pure,PMF.pure_map,Option.map_none,arrival,advance]; rfl
  | some p =>
    simp only [arriveCode,run_routeWith,Option.map_some,arrival,advance,PMF.map_comp]
    rw [← emit_law D (answerAt A n i) p ρ,PMF.map_comp]
    congr 1
    funext out
    exact arrivalRoute_law D A n R choose active tape i p out.1 out.2 ρ

private def nativeStep (tape : Tape A n) (j : ℕ) : Option (RowLabel D) → Program (Option (RowLabel D)) C.memory
  | none => Program.pure none _
  | some p => routeWith (Program.send (C.send j p.transcript p.control))
      (fun out => out.bind fun (m,c) => replyTo D A n R tape p.transcript ⟨m,c,p.memory⟩)

private theorem nativeStep_law (tape : Tape A n) (j : ℕ) (p : Option (RowLabel D)) (ρ : State C.memory) :
    ((nativeStep D A n R tape j p).run ρ).map (observe (restorePosition D A n R tape)) =
      (process C (R.protocol A.copies.protocol) n (R.valid n)).advance j
        (p.map (restorePosition D A n R tape ρ)) := by
  cases p with
  | none => simp only [nativeStep,Program.run_pure,PMF.pure_map]; rfl
  | some p =>
    simp only [nativeStep,run_routeWith,Option.map_some,Process.advance,process,PMF.map_comp]
    change ((Program.send (C.send j p.transcript p.control)).run ρ).map _ =
      ((C.send j p.transcript p.control).run ρ).map _
    rw [← run_send_observe,PMF.map_comp]
    congr 1
    funext out
    rcases out with ⟨_ | ⟨m,c⟩,s⟩
    · rfl
    · let t := p.transcript ++ [(m,wire A n R tape p.transcript m)]
      change (if R.valid n t then some (⟨t,c,p.memory⟩ : RowLabel D) else none).map
        (restorePosition D A n R tape s) =
          if R.valid n t then some ⟨tape,t,c,s⟩ else none
      split <;> rfl

def suffixCode (tape : Tape A n) (offset : ℕ) (p : Option (RowLabel D)) :
    ℕ → Program (Option (RowLabel D)) C.memory
  | 0 => Program.pure p _
  | later+1 => (suffixCode tape offset p later).continueWith (nativeStep D A n R tape (offset+later))

theorem suffix_law (tape : Tape A n) (offset : ℕ) (p : Option (RowLabel D)) (ρ : State C.memory) (later : ℕ) :
    ((suffixCode D A n R tape offset p later).run ρ).map (observe (restorePosition D A n R tape)) =
      suffix A n R offset (p.map (restorePosition D A n R tape ρ)) later := by
  induction later with
  | zero => simp only [suffixCode,suffix,Program.run_pure,PMF.pure_map]; rfl
  | succ j ih =>
    rw [suffixCode,suffix,run_observe_bind _ _ _ (restorePosition D A n R tape) _ _,ih]
    exact fun x s => nativeStep_law D A n R tape (offset+j) x s

private theorem suffix_none (offset : ℕ) (later : ℕ) :
    suffix A n R offset (none : Option (Native (C := C) A n R)) later = PMF.pure none := by
  induction later with
  | zero => rfl
  | succ j ih => rw [suffix,ih,PMF.pure_bind]; rfl

private abbrev hitPosition (seen : Selected D A n R) := seen.bind Prod.snd

/-- After receiving the key, resume the saved mask, run the digest
exchange with the recorder, and continue only the matching native sender. -/
def postKey (i : Fin (A.copies.count n)) (key : Bits (A.setup n).keyWidth) (z : Rest A n i)
    (saved : Option (SavedLabel D)) : Program (Option (RowLabel D)) C.memory :=
  let tape := inject A n i key z
  let offset := answerAt A n i+1
  let later := (R.protocol A.copies.protocol).rounds n - offset
  ((resume D A n R i key z saved).continueWith (arriveCode D A n R choose active tape i)).continueWith fun out =>
    suffixCode D A n R tape offset out later

theorem postKey_law (i : Fin (A.copies.count n)) (key : Bits (A.setup n).keyWidth) (z : Rest A n i)
    (saved : Option (SavedLabel D)) (ρ : State C.memory) :
    let tape := inject A n i key z
    ((postKey D A n R choose active i key z saved).run ρ).map (observe (restorePosition D A n R tape)) =
      (V19OrderedArrival.kernel D A n R choose active tape i (saved.map (restoreSaved D ρ))).map
        (hitPosition D A n R) := by
  let tape := inject A n i key z
  let offset := answerAt A n i+1
  let later := (R.protocol A.copies.protocol).rounds n - offset
  dsimp only
  unfold postKey
  rw [run_observe_bind _ _ _ (restorePosition D A n R tape) _ (fun x => suffix A n R offset x later),
    run_observe_bind _ _ _ (restoreRow D) _
      (fun x => (arrival D A n R choose tape i active x).map (hitPosition D A n R)),resume_law,PMF.pure_bind]
  · unfold V19OrderedArrival.kernel
    rw [PMF.bind_map,PMF.map_bind]
    congr 1
    funext out
    rcases out with _ | ⟨mark,row⟩
    · change suffix A n R offset (none : Option (Native (C := C) A n R)) later = _
      rw [suffix_none]
      simp only [OwfCommit.V19OrderedArrival.finish,PMF.pure_map]; rfl
    · simp only [OwfCommit.V19OrderedArrival.finish,PMF.map_comp]
      change suffix A n R offset row later = (suffix A n R offset row later).map _
      exact (PMF.map_id _).symm
  · exact fun x s => arrive_law D A n R choose active tape i x s
  · exact fun x s => suffix_law D A n R tape offset x s later

end NativeSuffix

section Readout

open V19PublicKey V19FirstHitContinuation
open private OwfCommit.V19OrderedCollision.respond OwfCommit.V19OrderedCollision.entry from V19OrderedCollision

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
variable (i : Fin ((S I f).copies.count n)) (w : ℕ)
  (chooseCopy : Predicate D (S I f) n) (activeCopy : Active (S I f) n)
  (slots : D.Memory → Fin ((S I f).copies.count n) → V19RecordedRun.Slots F n (2^w))
  (L : V19InstrumentReflection.Implementation C) (negate : Bool) (positive : 1 ≤ n)

/-- Attach a terminal measurement to the native continuation. The terminal
receives classical routing data and the interpreter supplies its live register. -/
def copySecond
    (read : Tape (S I f) n → Bits (F.width n) → Option (Bits (F.width n)) → Transcript → C.Control →
      Program (Option (Bits (F.width n))) C.memory)
    (key : Index.Keys F n) (target : Bits (F.width n)) (memory : CopyMemory D n I f i w) :
    Program (Option (Bits (F.width n))) C.memory :=
  let challenge := V19KeyInjection.send I f n key
  let tape := inject (S I f) n i challenge memory.1
  let entry := memory.2.1.bind (fun s => slots s.packet.memory i memory.2.2)
  (postKey D (S I f) n R chooseCopy activeCopy i challenge memory.1 memory.2.1).continueWith fun
    | none => Program.pure none _
    | some row => read tape target entry row.transcript row.control

/-- The readout obligation is local to a single terminal row. Both stages
retain the proved native law for the entire prefix and post-key protocol. -/
theorem copySecond_law
    (read : Tape (S I f) n → Bits (F.width n) → Option (Bits (F.width n)) → Transcript → C.Control →
      Program (Option (Bits (F.width n))) C.memory)
    (read_law : ∀ (tape : Tape (S I f) n) (a : Bits (F.width n)) (x : Option (Bits (F.width n)))
      (t : Transcript) (c : C.Control) (ρ : State C.memory),
      ((read tape a x t c).run ρ).map Prod.fst =
        V19RecordedCollision.candidate I f C R n i L negate positive a x tape (some ⟨tape,t,c,ρ⟩))
    (key : Index.Keys F n) (target : Bits (F.width n)) (memory : CopyMemory D n I f i w) (ρ : State C.memory) :
    ((copySecond D n R I f i w chooseCopy activeCopy slots read key target memory).run ρ).map Prod.fst =
      V19OrderedCollision.second I f D R n i chooseCopy activeCopy slots L negate positive key target
        (restoreCopy D n I f i w ρ memory) := by
  let challenge := V19KeyInjection.send I f n key
  let tape := inject (S I f) n i challenge memory.1
  let P := postKey D (S I f) n R chooseCopy activeCopy i challenge memory.1 memory.2.1
  let x := memory.2.1.bind (fun s => slots s.packet.memory i memory.2.2)
  let runRead := V19RecordedCollision.candidate I f C R n i L negate positive target x tape
  have law : ((P.run ρ).map (observe (restorePosition D (S I f) n R tape))).bind runRead =
      ((V19OrderedArrival.kernel D (S I f) n R chooseCopy activeCopy tape i
        (memory.2.1.map (restoreSaved D ρ))).map (hitPosition D (S I f) n R)).bind runRead :=
    congrArg (fun μ => μ.bind runRead) (postKey_law D (S I f) n R chooseCopy activeCopy i challenge _ _ ρ)
  have entry_eq : OwfCommit.V19OrderedCollision.entry I f D n i slots
      (restoreCopy D n I f i w ρ memory).2.1 (restoreCopy D n I f i w ρ memory).2.2 = x := by
    cases memory with
    | mk coins rest => rcases rest with ⟨_ | m,l⟩ <;> rfl
  unfold copySecond V19OrderedCollision.second OwfCommit.V19OrderedCollision.respond
  rw [entry_eq,Program.run_continueWith,PMF.map_bind]
  refine Eq.trans ?_ (Eq.trans law ?_)
  · rw [PMF.bind_map]
    congr 1
    funext out
    rcases out with ⟨_ | row,s⟩
    · simp only [Program.run_pure,PMF.pure_map]; rfl
    · exact read_law tape target x row.transcript row.control s
  · rw [PMF.bind_map]
    congr 1
    funext hit
    rcases hit with _ | ⟨mark,row⟩ <;> rfl

end Readout

end
end OwfCommit.V19UniformCollision
