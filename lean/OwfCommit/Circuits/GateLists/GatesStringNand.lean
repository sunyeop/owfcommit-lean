import OwfCommit.Circuits.GateLists.GatesString
import OwfCommit.Circuits.Simulation.SimulatorAccess

/-!
# Input-length uniform classical controls for string senders

Every control function has a NAND circuit family generated from the input
length and output position. A query is a serialization of the security
parameter, transcript and current private control. Measurement labels,
opening coordinates and gate locations occupy explicit additional fields.
Only classical input wires carry the contents of these fields.
-/

namespace OwfCommit.CircuitStringCommitment

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmPair (pair pack)
open WordAlgorithmSlice (joinWords join)
open WordAlgorithmTrace (record)
open WordAlgorithmJoin (digits)
open TerminalCircuitArm (Coord desc)
open CircuitGates (Circuit)
open CircuitSimulatorMask (UniformAccess)
open StringCommitment (Request Generated)
open GateStream (unary)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 2000

variable {X Y : Type} {r : X → ℕ} {u : X → Word} {v w : Y → Word}

/-- A total NAND word function, restricted to the specified queries.
Its behavior off that set of queries is arbitrary. -/
def Nand (v w : Y → Word) : Prop :=
  ∃ f : Message → Message, CircuitBoolean.Uniform f ∧ ∀ y, f (v y) = w y

theorem nand_iff : Nand v w ↔ Computes (fun y => (v y).length) v w := by
  refine ⟨?_,CircuitSimulatorMask.extension⟩
  rintro ⟨f,F,ok⟩
  exact (F.computes.restrict v).output ok

theorem Nand.run (H : Nand v w) (a : X → Y) (input : Fits r u)
    (enc : Computes r u (fun x => v (a x))) : Computes r u (fun x => w (a x)) :=
  enc.seq (((nand_iff.mp H).restrict a).raise (fits_of_computes enc input))

abbrev NandGenerated (m : ℕ → ℕ) := Nand unary (digits m)

theorem nand_generated_iff {m : ℕ → ℕ} : NandGenerated m ↔ Generated m := by
  rw [NandGenerated,nand_iff]
  refine ⟨fun h => h.raise (ArgumentImplementationJobs.unary_room id),fun h => h.raise ?_⟩
  exact (self _).mono fun n => by simp [unary]

structure NandIndex {q : Y → ℕ} (v : Y → Word) (C : ∀ y, Circuit (q y)) : Prop where
  depth : Nand v (digits fun y => (C y).depth)
  enable : UniformAccess v C

theorem nand_index_iff {q : Y → ℕ} {C : ∀ y, Circuit (q y)} :
    NandIndex v C ↔ Indexed (fun y => (v y).length) v C :=
  ⟨fun h => ⟨nand_iff.mp h.depth,CircuitSimulatorMask.access_iff.mp h.enable⟩,
   fun h => ⟨nand_iff.mpr h.depth,CircuitSimulatorMask.access_iff.mpr h.enable⟩⟩

theorem NandIndex.run {q : Y → ℕ} {C : ∀ y, Circuit (q y)}
    (H : NandIndex v C) (a : X → Y) (input : Fits r u)
    (enc : Computes r u (fun x => v (a x))) : Indexed r u (fun x => C (a x)) := by
  refine ⟨H.depth.run a input enc,?_⟩
  intro Z f p z k g b fits growth data K G
  exact H.enable.access (r := fun _ => 0) (a ∘ f) k g b fits (const _ 0)
    (data.seq ((enc.restrict f).raise growth)) K G

structure Query where
  n : ℕ
  history : Transcript
  control : Message

def Query.word (z : Query) : Word := pack z.n (joinWords (record z.history) z.control)

def query (n : X → ℕ) (h : X → Transcript) (c : X → Message) : X → Query := fun x =>
  ⟨n x,h x,c x⟩

theorem encode_query {n : X → ℕ} {h : X → Transcript} {c : X → Message}
    (Q : Request r u n h c) : Computes r u (fun x => (query n h c x).word) :=
  WordAlgorithmPair.mk Q.fit Q.security (join Q.fit Q.trace Q.control)

theorem parse_query (z : X → Query) (input : Fits r u)
    (H : Computes r u (fun x => (z x).word)) :
    Request r u (fun x => (z x).n) (fun x => (z x).history) (fun x => (z x).control) := by
  have B : Fits r (pair (fun x => (z x).n) (fun x =>
      joinWords (record (z x).history) (z x).control)) := fits_of_computes H input
  have n := H.seq (WordAlgorithmPair.head B)
  have body := H.seq (WordAlgorithmPair.tail B)
  obtain ⟨hist,ctl⟩ := WordAlgorithmSlice.split
    (u := fun x => record (z x).history) (v := fun x => (z x).control)
    (fits_of_computes body input)
  exact ⟨input,n,body.seq hist,body.seq ctl⟩

theorem parse_label (z : X → Query) (j : X → Word) (input : Fits r u)
    (H : Computes r u (fun x => joinWords (z x).word (j x))) :
    Request r u (fun x => (z x).n) (fun x => (z x).history) (fun x => (z x).control) ∧
      Computes r u j := by
  obtain ⟨q,k⟩ := WordAlgorithmSlice.split (u := fun x => (z x).word) (v := j)
    (fits_of_computes H input)
  exact ⟨parse_query z input (H.seq q),H.seq k⟩

variable {m : ℕ → ℕ} (A : Sender m)

abbrev Outcome := Σ z : Query, Coord (A.env z.n z.history z.control)
abbrev Register := Σ z : Query, Coord (A.width z.n)
abbrev Opening := Σ z : Register A, Fin (m z.1.n)

def observation (z : Outcome A) := joinWords z.1.word (desc z.2)
def privateWord (z : Register A) := joinWords z.1.word (desc z.2)
def coordinate (z : Opening A) := pack z.2.val (privateWord A z.1)

def reported (z : Outcome A) := A.report z.1.n z.1.history z.1.control z.2
def opened (z : Opening A) := A.opening z.1.1.n z.1.1.history z.1.1.control z.1.2 z.2

/-- Separate classical circuits return the message and next control,
and the bit and opening witness. No generator receives a quantum state. -/
structure NandUniform : Prop where
  width : NandGenerated A.width
  cap : NandGenerated A.cap
  env : ∀ n h c, A.env n h c ≤ A.cap n
  sweeps : ∀ n h c, (A.send n h c).depth ≤ A.cap n
  enabled : ∀ n h c, activeCount (A.send n h c) ≤ A.cap n
  length : ∀ n h c i, (A.report n h c i).1.length ≤ A.cap n ∧
    (A.report n h c i).2.length ≤ A.cap n
  ancillas : Nand Query.word (digits fun z => A.env z.n z.history z.control)
  send : NandIndex Query.word (fun z => A.send z.n z.history z.control)
  message : Nand (observation A) (fun z => (reported A z).1)
  next : Nand (observation A) (fun z => (reported A z).2)
  prepare : NandIndex Query.word (fun z => A.prepare z.n z.history z.control)
  read : NandIndex Query.word (fun z => A.read z.n z.history z.control)
  bit : Nand (coordinate A) (fun z => [(opened A z).1])
  witness : Nand (coordinate A) (fun z => (opened A z).2)
  accept : Nand (privateWord A) (fun z => [A.accept z.1.n z.1.history z.1.control z.2])

variable {A}

theorem NandUniform.uniform (a : NandUniform A) : Uniform A := by
  refine ⟨nand_generated_iff.mp a.width,nand_generated_iff.mp a.cap,a.env,a.sweeps,
    a.enabled,a.length,?_,?_,?_,?_,?_,?_⟩
  · intro X r n u c h Q
    have e := encode_query Q
    exact ⟨a.ancillas.run (query n h c) Q.fit e,a.send.run (query n h c) Q.fit e⟩
  · intro X r n u c h i Q I
    let obs := fun x => (⟨query n h c x,i x⟩ : Outcome A)
    have e := join Q.fit (encode_query Q) I
    exact ⟨a.message.run obs Q.fit e,a.next.run obs Q.fit e⟩
  · intro X r n u c h Q
    exact a.prepare.run (query n h c) Q.fit (encode_query Q)
  · intro X r n u c h Q
    exact a.read.run (query n h c) Q.fit (encode_query Q)
  · intro X r n u c h i j Q I J
    let z := fun x => (⟨⟨query n h c x,i x⟩,j x⟩ : Opening A)
    have e := WordAlgorithmPair.mk Q.fit J (join Q.fit (encode_query Q) I)
    exact ⟨a.bit.run z Q.fit e,a.witness.run z Q.fit e⟩
  · intro X r n u c h i Q I
    exact a.accept.run (fun x => ⟨query n h c x,i x⟩) Q.fit (join Q.fit (encode_query Q) I)

theorem Uniform.nand (a : Uniform A) : NandUniform A := by
  have base : Fits (fun z : Query => z.word.length) Query.word := self _
  have Q := parse_query id base (identity _ _)
  obtain ⟨anc,send⟩ := a.send Q
  have obs : Fits (fun z => (observation A z).length) (observation A) := self _
  obtain ⟨R,I⟩ := parse_label (fun z : Outcome A => z.1) (fun z => desc z.2)
    obs (identity _ _)
  obtain ⟨msg,next⟩ := a.report (fun z => z.2) R I
  have reg : Fits (fun z => (privateWord A z).length) (privateWord A) := self _
  obtain ⟨S,J⟩ := parse_label (fun z : Register A => z.1) (fun z => desc z.2)
    reg (identity _ _)
  have full : Fits (fun z => (coordinate A z).length)
      (pair (fun z : Opening A => z.2.val) (fun z => privateWord A z.1)) := self _
  obtain ⟨T,K⟩ := parse_label (fun z : Opening A => z.1.1) (fun z => desc z.1.2)
    full (WordAlgorithmPair.tail full)
  obtain ⟨bit,witness⟩ := a.opening (fun z => z.1.2) (fun z => z.2) T K
    (WordAlgorithmPair.head full)
  exact ⟨nand_generated_iff.mpr a.width,nand_generated_iff.mpr a.cap,a.env,a.sweeps,
    a.enabled,a.length,nand_iff.mpr anc,nand_index_iff.mpr send,nand_iff.mpr msg,nand_iff.mpr next,
    nand_index_iff.mpr (a.prepare Q),nand_index_iff.mpr (a.read Q),
    nand_iff.mpr bit,nand_iff.mpr witness,nand_iff.mpr (a.accept (fun z => z.2) S J)⟩

theorem nand_uniform_iff : NandUniform A ↔ Uniform A :=
  ⟨NandUniform.uniform,Uniform.nand⟩

open scoped ENNReal

def NandBinding (P : BitProtocol) (m : ℕ → ℕ) : Prop :=
  ∀ A : Sender m, NandUniform A → Negligible (fun n => ENNReal.ofReal |gap P A n|)

theorem nand_binding_iff (P : BitProtocol) (m : ℕ → ℕ) :
    NandBinding P m ↔ StringCommitment.Binding P m := by
  rw [← binding_iff]
  exact ⟨fun h A a => h A a.nand,fun h A a => h A a.uniform⟩

/-- Both the length generator and all classical control functions can be
specified exclusively by input-length uniform NAND circuit families. -/
theorem nand_binding {d : ℕ → ℕ} {f : FunctionFamily d}
    (hf : LengthNormalization.Secure f) (M : NandGenerated m) :
    NandBinding (ProtocolConstructionEndpoint.protocol hf) m :=
  (nand_binding_iff _ _).2 (StringCommitment.security_of_generated_length hf (nand_generated_iff.mp M)).2.2

end OwfCommit.CircuitStringCommitment
