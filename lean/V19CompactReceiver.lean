import V19PublicTraffic
import ClassicalMessageTheorem

/-! Compact classical traffic for an arbitrary quantum receiver. The same
measured instrument acts on private memory at each step, with the reference
carried along. A terminal abort retains its incoming sender field. -/
namespace OwfCommit.V19CompactReceiver

open ClassicalInteraction Matrix
open scoped BigOperators ComplexOrder ENNReal
set_option backward.isDefEq.respectTransparency false

abbrev Codec := V19CompactOpening.Codec

structure Incoming (H M : Type) where
  pack : H → Message → M
  unpack : H → M → Message
  unpack_pack : ∀ h m, unpack h (pack h m) = m

/-- An omitted field is the fixed word for that slot. Every deviation keeps
the original word, including an input that causes immediate abort. -/
def Incoming.fixed {H : Type} (known : H → Option Message) : Incoming H (Option Message) where
  pack h m := V19PublicTraffic.field (known h) m
  unpack h m := m.getD ((known h).getD [])
  unpack_pack h m := by
    by_cases eq : known h = some m <;> simp [V19PublicTraffic.field, eq]

def Incoming.schedule (S : V19PublicTraffic.Schedule) :
    Incoming V19PublicTraffic.History (Option Message) :=
  .fixed fun h => (S (V19PublicTraffic.unpack S h)).sender

@[simp] theorem Incoming.schedule_pack (S : V19PublicTraffic.Schedule) (t : Transcript) (m : Message) :
    (Incoming.schedule S).pack (V19PublicTraffic.pack S t) m = V19PublicTraffic.field (S t).sender m := by
  change V19PublicTraffic.field (S ((V19PublicTraffic.codec S).unpack ((V19PublicTraffic.codec S).pack t))).sender m = _
  rw [(V19PublicTraffic.codec S).unpack_pack]

structure Receiver (H M : Type) where
  privateDim : ℕ
  referenceDim : ℕ
  messages : Finset Message
  initial : JointOperator privateDim referenceDim
  initial_pos : initial.PosSemidef
  initial_trace : initial.trace = 1
  step : H → M → Instrument (Option (↥messages)) privateDim

abbrev Receiver.Reply {H M : Type} (A : Receiver H M) := ↥A.messages

variable {H M : Type}

def Receiver.toWire (E : Codec H) (K : Incoming H M) (A : Receiver H M) : QuantumReceiver where
  privateDim := A.privateDim
  referenceDim := A.referenceDim
  messages := A.messages
  initial := A.initial
  initial_pos := A.initial_pos
  initial_trace := A.initial_trace
  step t m := A.step (E.pack t) (K.pack (E.pack t) m)

def Receiver.ofWire (E : Codec H) (K : Incoming H M) (R : QuantumReceiver) : Receiver H M where
  privateDim := R.privateDim
  referenceDim := R.referenceDim
  messages := R.messages
  initial := R.initial
  initial_pos := R.initial_pos
  initial_trace := R.initial_trace
  step h m := R.step (E.unpack h) (K.unpack h m)

@[simp] theorem toWire_ofWire (E : Codec H) (K : Incoming H M) (R : QuantumReceiver) :
    (Receiver.ofWire E K R).toWire E K = R := by
  cases R
  simp only [Receiver.toWire, Receiver.ofWire, E.unpack_pack, K.unpack_pack]

@[simp] theorem ofWire_toWire_step (E : Codec H) (K : Incoming H M) (A : Receiver H M)
    (t : Transcript) (m : Message) :
    (Receiver.ofWire E K (A.toWire E K)).step (E.pack t) (K.pack (E.pack t) m) =
      A.step (E.pack t) (K.pack (E.pack t) m) := by
  simp only [Receiver.toWire, Receiver.ofWire, E.unpack_pack, K.unpack_pack]

/-- Temporary branch data. The final register below retains only the encoded
successful history and, on abort, the compact sender field at the last step. -/
def Trace (M Reply : Type) : ℕ → Type
  | 0 => Unit
  | k + 1 => M × Option (Reply × Trace M Reply k)

def advance (E : Codec H) (K : Incoming H M) (h : H) (m : M) (r : Message) : H :=
  E.pack (E.unpack h ++ [(K.unpack h m, r)])

@[simp] theorem advance_pack (E : Codec H) (K : Incoming H M) (t : Transcript)
    (m r : Message) : advance E K (E.pack t) (K.pack (E.pack t) m) r = E.pack (t ++ [(m,r)]) := by
  simp [advance, E.unpack_pack, K.unpack_pack]

theorem advance_schedule (S : V19PublicTraffic.Schedule) (t : Transcript) (m r : Message) :
    advance (V19PublicTraffic.codec S) (Incoming.schedule S) (V19PublicTraffic.pack S t)
        ((Incoming.schedule S).pack (V19PublicTraffic.pack S t) m) r =
      (t.length + 1, (V19PublicTraffic.pack S t).2 ++ V19PublicTraffic.observe t.length (S t) (m,r)) :=
  (advance_pack (V19PublicTraffic.codec S) (Incoming.schedule S) t m r).trans
    (V19PublicTraffic.online S t (m,r))

def encode (E : Codec H) (K : Incoming H M) {messages : Finset Message} :
    (k : ℕ) → Transcript → PublicTrace (↥messages) k → Trace M (↥messages) k
  | 0, _, _ => ()
  | _ + 1, t, (m, none) => (K.pack (E.pack t) m, none)
  | k + 1, t, (m, some (r, rest)) =>
    (K.pack (E.pack t) m, some (r, encode E K k (t ++ [(m, r.val)]) rest))

def replay (P : BitProtocol) (E : Codec H) (K : Incoming H M) {messages : Finset Message}
    (n : ℕ) (b : Bool) (s : Bits (P.senderCoins n)) :
    (k : ℕ) → H → ReplyPath (↥messages) k → Trace M (↥messages) k
  | 0, _, _ => ()
  | _ + 1, h, none => (K.pack h (P.send n b s (E.unpack h)), none)
  | k + 1, h, some (r, rest) =>
    let m := K.pack h (P.send n b s (E.unpack h))
    (m, some (r, replay P E K n b s k (advance E K h m r.val) rest))

theorem replay_pack (P : BitProtocol) (E : Codec H) (K : Incoming H M) (A : Receiver H M)
    (n : ℕ) (b : Bool) (s : Bits (P.senderCoins n)) (k : ℕ) (t : Transcript)
    (path : ReplyPath A.Reply k) :
    replay P E K n b s k (E.pack t) path =
      encode E K k t (ClassicalInteraction.replay P (A.toWire E K) n b s k t path) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    change Option (A.Reply × ReplyPath A.Reply k) at path
    rcases path with _ | ⟨r, rest⟩ <;>
      simp [replay, ClassicalInteraction.replay, encode, E.unpack_pack, advance_pack, ih]

/-- Apply the selected private instrument with its reference extension. When
the reply is `none`, apply the abort branch and stop immediately. -/
noncomputable def Receiver.runBranch (A : Receiver H M) (E : Codec H) (K : Incoming H M) :
    (k : ℕ) → H → Trace M A.Reply k →
    JointOperator A.privateDim A.referenceDim → JointOperator A.privateDim A.referenceDim
  | 0, _, _, ρ => ρ
  | _ + 1, h, (m, none), ρ => (A.step h m).branch none ρ
  | k + 1, h, (m, some (r, rest)), ρ =>
    A.runBranch E K k (advance E K h m r.val) rest ((A.step h m).branch (some r) ρ)

theorem abort_branch (A : Receiver H M) (E : Codec H) (K : Incoming H M) (k : ℕ)
    (h : H) (m : M) (ρ : JointOperator A.privateDim A.referenceDim) :
    A.runBranch E K (k + 1) h (m,none) ρ = (A.step h m).branch none ρ := rfl

theorem runBranch_encode (A : Receiver H M) (E : Codec H) (K : Incoming H M) (k : ℕ)
    (t : Transcript) (u : PublicTrace A.Reply k) (ρ : JointOperator A.privateDim A.referenceDim) :
    A.runBranch E K k (E.pack t) (encode E K k t u) ρ = (A.toWire E K).runBranch k t u ρ := by
  induction k generalizing t ρ with
  | zero => rfl
  | succ k ih =>
    change Message × Option (A.Reply × PublicTrace A.Reply k) at u
    rcases u with ⟨m, _ | ⟨r,rest⟩⟩
    · rfl
    · simp [encode, Receiver.runBranch, QuantumReceiver.runBranch, advance_pack, ih, Receiver.toWire]

theorem sum_replay_trace (P : BitProtocol) (A : Receiver H M) (E : Codec H) (K : Incoming H M)
    (n : ℕ) (b : Bool) (s : Bits (P.senderCoins n)) (k : ℕ) (t : Transcript)
    (ρ : JointOperator A.privateDim A.referenceDim) :
    (∑ path : ReplyPath A.Reply k,
      (A.runBranch E K k (E.pack t) (replay P E K n b s k (E.pack t) path) ρ).trace) = ρ.trace := by
  apply (Eq.trans ?_ (ClassicalInteraction.sum_replay_trace P (A.toWire E K) n b s k t ρ))
  apply Finset.sum_congr rfl
  intro path _
  rw [replay_pack P E K A, runBranch_encode]

/-- The outer option distinguishes completion from abort. Thus an abort
after a fixed omitted sender word is still distinct from completion. -/
abbrev PublicLabel (H M : Type) := H × Option M

def terminal (E : Codec H) (K : Incoming H M) {messages : Finset Message} :
    (k : ℕ) → H → Trace M (↥messages) k → PublicLabel H M
  | 0, h, _ => (h,none)
  | _ + 1, h, (m,none) => (h,some m)
  | k + 1, h, (m,some (r,rest)) => terminal E K k (advance E K h m r.val) rest

def ordinary {messages : Finset Message} :
    (k : ℕ) → PublicTrace (↥messages) k → Transcript × Option Message
  | 0, _ => ([],none)
  | _ + 1, (m,none) => ([],some m)
  | k + 1, (m,some (r,rest)) =>
    let result := ordinary k rest
    ((m,r.val) :: result.1,result.2)

theorem ordinary_injective {messages : Finset Message} (k : ℕ) :
    Function.Injective (ordinary (messages := messages) k) := by
  induction k with
  | zero => intro u v _; exact Subsingleton.elim (α := Unit) u v
  | succ k ih =>
    intro u v eq
    change Message × Option ((↥messages) × PublicTrace (↥messages) k) at u v
    rcases u with ⟨m, _ | ⟨r,u⟩⟩ <;> rcases v with ⟨m', _ | ⟨r',v⟩⟩
    · have h : m = m' := Option.some.inj (congrArg Prod.snd eq)
      subst m'; rfl
    · have h := congrArg Prod.fst eq
      cases h
    · have h := congrArg Prod.fst eq
      cases h
    · have h : (m,r.val) :: (ordinary k u).1 = (m',r'.val) :: (ordinary k v).1 :=
        congrArg Prod.fst eq
      obtain ⟨head,tail⟩ := List.cons.inj h
      have h₁ : m = m' := congrArg Prod.fst head
      have h₂ : r = r' := Subtype.ext (congrArg Prod.snd head)
      have abort := congrArg (fun q : Transcript × Option Message => q.2) eq
      change (ordinary k u).2 = (ordinary k v).2 at abort
      have h₃ : u = v := ih (Prod.ext tail abort)
      subst m'; subst r'; subst v; rfl

def publicCode (E : Codec H) (K : Incoming H M) (q : Transcript × Option Message) : PublicLabel H M :=
  (E.pack q.1,q.2.map (K.pack (E.pack q.1)))

def decodePublic (E : Codec H) (K : Incoming H M) (u : PublicLabel H M) : Transcript × Option Message :=
  (E.unpack u.1,u.2.map (K.unpack u.1))

@[simp] theorem decodePublic_code (E : Codec H) (K : Incoming H M) (q : Transcript × Option Message) :
    decodePublic E K (publicCode E K q) = q := by
  cases q with
  | mk t m => cases m <;> simp [decodePublic, publicCode, E.unpack_pack, K.unpack_pack]

theorem publicCode_injective (E : Codec H) (K : Incoming H M) : Function.Injective (publicCode E K) := by
  exact Function.LeftInverse.injective (decodePublic_code E K)

theorem terminal_encode (E : Codec H) (K : Incoming H M) {messages : Finset Message}
    (k : ℕ) (t : Transcript) (u : PublicTrace (↥messages) k) :
    terminal E K k (E.pack t) (encode E K k t u) =
      publicCode E K (t ++ (ordinary k u).1,(ordinary k u).2) := by
  induction k generalizing t with
  | zero => simp [terminal, ordinary, publicCode]
  | succ k ih =>
    change Message × Option ((↥messages) × PublicTrace (↥messages) k) at u
    rcases u with ⟨m, _ | ⟨r,rest⟩⟩
    · simp [terminal, encode, ordinary, publicCode]
    · simp [terminal, encode, ordinary, advance_pack, ih, List.append_assoc]

theorem terminal_encode_injective (E : Codec H) (K : Incoming H M) {messages : Finset Message}
    (k : ℕ) : Function.Injective fun u : PublicTrace (↥messages) k =>
      terminal E K k (E.pack []) (encode E K k [] u) := by
  intro u v h
  apply ordinary_injective k
  apply publicCode_injective E K
  simpa only [terminal_encode, List.nil_append, Prod.mk.eta] using h

section Views

variable (P : BitProtocol) (n : ℕ) (E : Codec H) (K : Incoming H M) (A : Receiver H M)

/-- Only the compact labels generated by actual public replay are in the
classical register. The two committed bits use the same label space. -/
noncomputable def terminalLabels : Finset (PublicLabel H M) := by
  classical
  exact Finset.univ.image fun x : Bool × Bits (P.senderCoins n) × ReplyPath A.Reply (P.rounds n) =>
    terminal E K (P.rounds n) (E.pack []) (replay P E K n x.1 x.2.1 (P.rounds n) (E.pack []) x.2.2)

abbrev Label := ↥(terminalLabels P n E K A)

noncomputable def replayLabel (b : Bool) (s : Bits (P.senderCoins n))
    (path : ReplyPath A.Reply (P.rounds n)) : Label P n E K A := by
  classical
  refine ⟨terminal E K (P.rounds n) (E.pack []) (replay P E K n b s (P.rounds n) (E.pack []) path), ?_⟩
  exact Finset.mem_image.mpr ⟨(b,s,path),Finset.mem_univ _,rfl⟩

noncomputable def labelOf (u : ClassicalInteraction.Label P n (A.toWire E K)) : Label P n E K A := by
  classical
  refine ⟨terminal E K (P.rounds n) (E.pack []) (encode E K (P.rounds n) [] u.val), ?_⟩
  have hu := u.property
  unfold ClassicalInteraction.terminalLabels at hu
  rw [Finset.mem_image] at hu
  obtain ⟨⟨b,s,path⟩,_,eq⟩ := hu
  refine Finset.mem_image.mpr ⟨(b,s,path),Finset.mem_univ _,?_⟩
  change terminal E K (P.rounds n) (E.pack []) (replay P E K n b s (P.rounds n) (E.pack []) path) = _
  rw [replay_pack P E K A, eq]

@[simp] theorem labelOf_replayLabel (b : Bool) (s : Bits (P.senderCoins n))
    (path : ReplyPath A.Reply (P.rounds n)) :
    labelOf P n E K A (ClassicalInteraction.replayLabel P (A.toWire E K) n b s path) =
      replayLabel P n E K A b s path := by
  apply Subtype.ext
  exact congrArg (terminal E K (P.rounds n) (E.pack [])) (replay_pack P E K A n b s _ [] path).symm

theorem labelOf_injective : Function.Injective (labelOf P n E K A) := by
  intro u v h
  apply Subtype.ext
  exact terminal_encode_injective E K (P.rounds n) (congrArg Subtype.val h)

/-- Relabel only the public classical register. The encoding retains the
actual message at any omitted slot when it differs from the scheduled word. -/
noncomputable def labelEquiv : ClassicalInteraction.Label P n (A.toWire E K) ≃ Label P n E K A :=
  Equiv.ofBijective (labelOf P n E K A) ⟨labelOf_injective P n E K A, by
    classical
    intro u
    obtain ⟨⟨b,s,path⟩,_,eq⟩ := Finset.mem_image.mp u.property
    refine ⟨ClassicalInteraction.replayLabel P (A.toWire E K) n b s path, ?_⟩
    rw [labelOf_replayLabel]
    exact Subtype.ext eq⟩

/-- Add the joint receiver/reference states of the measured paths with this
compact terminal label, for a fixed sender tape. -/
noncomputable def tapeBlock (b : Bool) (s : Bits (P.senderCoins n)) (u : Label P n E K A) :
    JointOperator A.privateDim A.referenceDim := by
  classical
  exact ∑ path, if replayLabel P n E K A b s path = u then
    A.runBranch E K (P.rounds n) (E.pack [])
      (replay P E K n b s (P.rounds n) (E.pack []) path) A.initial else 0

theorem tapeBlock_eq (b : Bool) (s : Bits (P.senderCoins n))
    (u : ClassicalInteraction.Label P n (A.toWire E K)) :
    tapeBlock P n E K A b s (labelEquiv P n E K A u) =
      ClassicalInteraction.tapeBlock P (A.toWire E K) n b s u := by
  classical
  change tapeBlock P n E K A b s (labelOf P n E K A u) = _
  unfold tapeBlock ClassicalInteraction.tapeBlock
  apply Finset.sum_congr rfl
  intro path _
  rw [← labelOf_replayLabel]
  by_cases eq : ClassicalInteraction.replayLabel P (A.toWire E K) n b s path = u
  · rw [ite_eq_left (congrArg (labelOf P n E K A) eq), ite_eq_left eq, replay_pack P E K A, runBranch_encode]
    exact congrArg (fun v : ClassicalInteraction.Label P n (A.toWire E K) =>
      (A.toWire E K).runBranch (P.rounds n) [] v.val A.initial) eq
  · rw [ite_eq_right (fun e => eq (labelOf_injective P n E K A e)), ite_eq_right eq]

noncomputable def block (b : Bool) (u : Label P n E K A) : JointOperator A.privateDim A.referenceDim :=
  (Fintype.card (Bits (P.senderCoins n)) : ℝ)⁻¹ • ∑ s, tapeBlock P n E K A b s u

theorem block_eq (b : Bool) (u : ClassicalInteraction.Label P n (A.toWire E K)) :
    block P n E K A b (labelEquiv P n E K A u) =
      ClassicalInteraction.block P (A.toWire E K) n b u := by
  unfold block ClassicalInteraction.block
  simp_rw [tapeBlock_eq]

noncomputable def probability (b : Bool) (u : Label P n E K A) : ℝ :=
  (block P n E K A b u).trace.re

theorem probability_eq (b : Bool) (u : ClassicalInteraction.Label P n (A.toWire E K)) :
    probability P n E K A b (labelEquiv P n E K A u) =
      ClassicalInteraction.probability P (A.toWire E K) n b u := by
  rw [probability, block_eq]
  rfl

/-- A compact label has the same conditional receiver/reference state in the
two experiments. Its unique decoded branch can be replayed on compact input. -/
noncomputable def conditional (u : Label P n E K A) : JointOperator A.privateDim A.referenceDim := by
  classical
  let ρ := A.runBranch E K (P.rounds n) (E.pack [])
    (encode E K (P.rounds n) [] ((labelEquiv P n E K A).symm u).val) A.initial
  exact if ρ.trace.re = 0 then A.initial else ρ.trace.re⁻¹ • ρ

theorem conditional_eq (u : ClassicalInteraction.Label P n (A.toWire E K)) :
    conditional P n E K A (labelEquiv P n E K A u) =
      ClassicalInteraction.conditional P (A.toWire E K) n u := by
  simp only [conditional, ClassicalInteraction.conditional, Equiv.symm_apply_apply, runBranch_encode]
  rfl

theorem probability_nonneg (b : Bool) (u : Label P n E K A) : 0 ≤ probability P n E K A b u := by
  obtain ⟨v,rfl⟩ := (labelEquiv P n E K A).surjective u
  rw [probability_eq]
  exact ClassicalInteraction.probability_nonneg P (A.toWire E K) n b v

theorem sum_probability (b : Bool) : (∑ u, probability P n E K A b u) = 1 := by
  rw [← (labelEquiv P n E K A).sum_comp (probability P n E K A b)]
  simp_rw [probability_eq]
  exact ClassicalInteraction.sum_probability P (A.toWire E K) n b

theorem conditional_pos (u : Label P n E K A) : (conditional P n E K A u).PosSemidef := by
  obtain ⟨v,rfl⟩ := (labelEquiv P n E K A).surjective u
  rw [conditional_eq]
  exact ClassicalInteraction.conditional_pos P (A.toWire E K) n v

theorem conditional_trace (u : Label P n E K A) : (conditional P n E K A u).trace = 1 := by
  obtain ⟨v,rfl⟩ := (labelEquiv P n E K A).surjective u
  rw [conditional_eq]
  exact ClassicalInteraction.conditional_trace P (A.toWire E K) n v

/-- The cq state of the actual compact run, including the terminal compact
label, private memory and untouched reference. -/
noncomputable def views : ReceiverViews := by
  classical
  exact TranscriptDistance.views (probability P n E K A)
    (fun u => jointToOperator (conditional P n E K A u)) (probability_nonneg P n E K A)
    (sum_probability P n E K A) (fun u => jointToOperator_pos (conditional_pos P n E K A u))
    (fun u => (trace_jointToOperator _).trans (conditional_trace P n E K A u))

noncomputable def viewEquiv : Fin (ClassicalInteraction.views P n (A.toWire E K)).dim ≃
    Fin (views P n E K A).dim := by
  classical
  exact (Fintype.equivFin _).symm.trans
    ((Equiv.prodCongr (Equiv.refl (Fin (A.privateDim * A.referenceDim))) (labelEquiv P n E K A)).trans
      (Fintype.equivFin _))

private theorem weightedBlocks_reindex (b : Bool) :
    (by
      classical
      exact TranscriptDistance.weightedBlocks (probability P n E K A b)
        (fun u => jointToOperator (conditional P n E K A u))) =
    (by
      classical
      let e := Equiv.prodCongr (Equiv.refl (Fin (A.privateDim * A.referenceDim))) (labelEquiv P n E K A)
      exact reindex e e (TranscriptDistance.weightedBlocks
        (ClassicalInteraction.probability P (A.toWire E K) n b)
        (fun v => jointToOperator (ClassicalInteraction.conditional P (A.toWire E K) n v)))) := by
  classical
  ext ⟨i,u⟩ ⟨j,v⟩ : 1
  let e := labelEquiv P n E K A
  change TranscriptDistance.weightedBlocks (probability P n E K A b)
      (fun u => jointToOperator (conditional P n E K A u)) (i,u) (j,v) =
    TranscriptDistance.weightedBlocks (ClassicalInteraction.probability P (A.toWire E K) n b)
      (fun v => jointToOperator (ClassicalInteraction.conditional P (A.toWire E K) n v))
      (i,e.symm u) (j,e.symm v)
  by_cases same : u = v
  · subst v
    obtain ⟨a,rfl⟩ := e.surjective u
    simp only [TranscriptDistance.weightedBlocks, Matrix.blockDiagonal_apply,
      ↓reduceIte, Equiv.symm_apply_apply, e, probability_eq, conditional_eq]
  · have different : e.symm u ≠ e.symm v := fun h => same (e.symm.injective h)
    simp [TranscriptDistance.weightedBlocks, Matrix.blockDiagonal_apply, same, different]

/-- An exact simultaneous reindexing of both cq states. No quantum basis
coordinate is changed within any public label block. -/
theorem views_reindex (b : Bool) :
    (views P n E K A).state b = reindex (viewEquiv P n E K A) (viewEquiv P n E K A)
      ((ClassicalInteraction.views P n (A.toWire E K)).state b) := by
  classical
  unfold views ClassicalInteraction.views TranscriptDistance.views
  dsimp only
  rw [weightedBlocks_reindex P n E K A b]
  ext i j : 1
  simp [viewEquiv, Matrix.reindex_apply]
  rfl

theorem traceDistance_views : (views P n E K A).traceDistance =
    (ClassicalInteraction.views P n (A.toWire E K)).traceDistance := by
  classical
  unfold views
  rw [TranscriptDistance.traceDistance_views, ClassicalInteraction.traceDistance_views]
  rw [← (labelEquiv P n E K A).sum_comp (fun u => |probability P n E K A false u - probability P n E K A true u|)]
  simp only [probability_eq]

theorem traceDistance_ofWire (R : QuantumReceiver) :
    (views P n E K (Receiver.ofWire E K R)).traceDistance = (ClassicalInteraction.views P n R).traceDistance := by
  rw [traceDistance_views, toWire_ofWire]

end Views

/-- A common negligible bound for the compact views of all receiver families,
allowing the public codecs to depend on the security parameter. -/
def Hiding (P : BitProtocol) {Hs Ms : ℕ → Type} (E : ∀ n, Codec (Hs n))
    (K : ∀ n, Incoming (Hs n) (Ms n)) : Prop :=
  ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
    ∀ (A : ∀ n, Receiver (Hs n) (Ms n)) n, (views P n (E n) (K n) (A n)).traceDistance ≤ ε n

theorem hiding_iff (B : SenderSemantics) (P : BitProtocol) {Hs Ms : ℕ → Type}
    (E : ∀ n, Codec (Hs n)) (K : ∀ n, Incoming (Hs n) (Ms n)) :
    Hiding P E K ↔ StatisticallyHiding B.execution P := by
  constructor
  · rintro ⟨ε, hε, bound⟩
    refine ⟨ε, hε, fun n R => ?_⟩
    change (ClassicalInteraction.views P n R).traceDistance ≤ ε n
    rw [← traceDistance_ofWire P n (E n) (K n) R]
    exact bound (fun j => Receiver.ofWire (E j) (K j) R) n
  · rintro ⟨ε, hε, bound⟩
    refine ⟨ε, hε, fun A n => ?_⟩
    rw [traceDistance_views]
    exact bound n ((A n).toWire (E n) (K n))

end OwfCommit.V19CompactReceiver
