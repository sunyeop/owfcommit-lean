import OwfCommit.Simulation.SimulatorCost
import OwfCommit.Simulation.VerifiedSimulation
import OwfCommit.Quantum.KrausEquality

/-!
# Cost of simulating a challenge guess

Assemble the forward interaction and both phase operations from gates with specified actions
and resource bounds. The polynomial clock counts gate generation, execution of the rewind
circuit and the surrounding classical control.
-/
namespace OwfCommit.GuessCircuitCost

open HamiltonianProtocol Matrix ProtocolCost SequentialSoundness SimulatorCost
open VerifiedSimulation

noncomputable section

/-- A slot in the fixed chronological forward schedule. The transcript, sender tape, sampled
    rank, challenge and flags are wire data. There is no program slot for each possible history. -/
inductive ForwardOp (P : BitProtocol) (n h : ℕ) where
  | guess
  | rankBit (trial : Fin n) (bit : Fin (Nat.clog 2 h.factorial))
  | acceptRank (trial : Fin n)
  | selectRank
  | unrank (vertex : Fin h)
  | matrixBit (edge : Edge h)
  | senderBit (edge : Edge h) (coin : Fin (P.senderCoins n))
  | send (edge : Edge h) (exchange : Fin (P.rounds n))
  | reply (edge : Edge h) (exchange : Fin (P.rounds n))
  | record (edge : Edge h) (exchange : Fin (P.rounds n))
  | challenge
  | matchFlag
  | opening (edge : Edge h)
  | response
  | finalize

private def trial (P : BitProtocol) (n h : ℕ) (i : Fin n) : List (ForwardOp P n h) :=
  (List.finRange (Nat.clog 2 h.factorial)).map (.rankBit i) ++ [.acceptRank i]

private def session (P : BitProtocol) (n h : ℕ) (edge : Edge h) : List (ForwardOp P n h) :=
  [.matrixBit edge] ++ (List.finRange (P.senderCoins n)).map (.senderBit edge) ++
    (List.finRange (P.rounds n)).flatMap (fun i => [.send edge i, .reply edge i, .record edge i])

/-- The first accepted trial and the fallback are selected reversibly. Matrix entries are
    processed in lexicographic order. Challenge and response slots keep aborts and previous
    records available for uncomputation. -/
def forward (P : BitProtocol) (n h : ℕ) : List (ForwardOp P n h) :=
  [.guess] ++ (List.finRange n).flatMap (trial P n h) ++ [.selectRank] ++
    (List.finRange h).map .unrank ++ (edgeOrder h).flatMap (session P n h) ++
    [.challenge, .matchFlag] ++ (edgeOrder h).map .opening ++ [.response, .finalize]

inductive PhaseOp (workBits : ℕ) where
  | phaseMatch
  | testBlank (bit : Fin workBits) (undo : Bool)
  | phaseBlank

/-- Compare the work register with the blank label, apply the phase and clean the comparison. -/
def zeroPhase (w : ℕ) : List (PhaseOp w) :=
  (List.finRange w).map (fun i => .testBlank i false) ++ [.phaseBlank] ++
    (List.finRange w).reverse.map (fun i => .testBlank i true)

@[simp] theorem zeroPhase_length (w : ℕ) : (zeroPhase w).length = 2 * w + 1 := by
  simp [zeroPhase]
  omega

private theorem flatMap_const {α β : Type} (l : List α) (f : α → List β) (k : ℕ)
    (hf : ∀ a, (f a).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [hf, ih, Nat.succ_mul, Nat.add_comm]

theorem forward_length (P : BitProtocol) (n h : ℕ) :
    (forward P n h).length = 6 + n * (Nat.clog 2 h.factorial + 1) + h +
      (edgeOrder h).length * (P.senderCoins n + 3 * P.rounds n + 2) := by
  have ht (i) : (trial P n h i).length = Nat.clog 2 h.factorial + 1 := by simp [trial]
  have hs (e) : (session P n h e).length = P.senderCoins n + 3 * P.rounds n + 1 := by
    have hx := flatMap_const (List.finRange (P.rounds n))
      (fun i => [ForwardOp.send (P := P) (n := n) e i, .reply e i, .record e i]) 3 (fun _ => rfl)
    simp only [session, List.length_append, List.length_cons, List.length_nil, List.length_map,
      hx, List.length_finRange]
    ring
  simp only [forward, List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_finRange, flatMap_const _ _ _ ht, flatMap_const _ _ _ hs]
  ring

/-- Bounds on the public loop lengths of a single run of the commitment protocol. -/
def ProtocolPolynomial (P : BitProtocol) : Prop :=
  ∃ c k : ℕ, ∀ n, P.senderCoins n + P.rounds n ≤ c * (n+1)^k

private def PolynomialOn {I : Type} (s f : I → ℕ) : Prop :=
  ∃ c k : ℕ, ∀ i, f i ≤ c * s i ^ k

namespace PolynomialOn

private theorem mono {I : Type} {s f g : I → ℕ} (hg : PolynomialOn s g) (h : ∀ i, f i ≤ g i) :
    PolynomialOn s f := by
  obtain ⟨c,k,hg⟩ := hg
  exact ⟨c,k,fun i => (h i).trans (hg i)⟩

private theorem constant {I : Type} (s : I → ℕ) (c : ℕ) : PolynomialOn s (fun _ => c) :=
  ⟨c,0,by simp⟩

private theorem self {I : Type} (s : I → ℕ) : PolynomialOn s s := ⟨1,1,by simp⟩

private theorem add {I : Type} {s f g : I → ℕ} (hs : ∀ i, 1 ≤ s i)
    (hf : PolynomialOn s f) (hg : PolynomialOn s g) : PolynomialOn s (fun i => f i + g i) := by
  obtain ⟨c,k,hf⟩ := hf
  obtain ⟨b,l,hg⟩ := hg
  refine ⟨c+b,k+l,fun i => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add
    ((hf i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (hs i) (by omega))))
    ((hg i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (hs i) (by omega))))

private theorem mul {I : Type} {s f g : I → ℕ} (hf : PolynomialOn s f) (hg : PolynomialOn s g) :
    PolynomialOn s (fun i => f i * g i) := by
  obtain ⟨c,k,hf⟩ := hf
  obtain ⟨b,l,hg⟩ := hg
  refine ⟨c*b,k+l,fun i => (Nat.mul_le_mul (hf i) (hg i)).trans_eq ?_⟩
  rw [pow_add]
  ring

private theorem compose {I : Type} {s t f : I → ℕ} (ht : PolynomialOn s t) (hf : PolynomialOn t f) :
    PolynomialOn s f := by
  obtain ⟨a,b,ht⟩ := ht
  obtain ⟨c,k,hf⟩ := hf
  refine ⟨c*a^k,b*k,fun i => (hf i).trans ?_⟩
  refine (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (ht i) k)).trans_eq ?_
  rw [mul_pow, ← pow_mul, Nat.mul_assoc]

end PolynomialOn

private theorem size_pos (n h d : ℕ) : 1 ≤ size n h d := by unfold size; omega

theorem forward_length_poly (P : BitProtocol) (hP : ProtocolPolynomial P) :
    ∃ c k : ℕ, ∀ n h d, (forward P n h).length ≤ c * size n h d ^ k := by
  let Input := ℕ × ℕ × ℕ
  let z (j : Input) := size j.1 j.2.1 j.2.2
  have hz (j) : 1 ≤ z j := size_pos ..
  have hn : PolynomialOn z (fun j => j.1) := (PolynomialOn.self z).mono (by intro; unfold z size; omega)
  have hh : PolynomialOn z (fun j => j.2.1) := (PolynomialOn.self z).mono (by intro; unfold z size; omega)
  have hp : PolynomialOn z (fun j => P.senderCoins j.1 + P.rounds j.1) := by
    obtain ⟨c,k,hp⟩ := hP
    refine ⟨c,k,fun j => (hp _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))⟩
    unfold z size
    omega
  have hsq : PolynomialOn z (fun j => j.2.1 ^ 2) := by simpa only [pow_two] using hh.mul hh
  have hrank : PolynomialOn z (fun j => Nat.clog 2 j.2.1.factorial) := hsq.mono fun j => by
    simpa only [one_mul] using PermutationDecoder.bits_bound j.2.1 1
  have hedge : PolynomialOn z (fun j => (edgeOrder j.2.1).length) := hsq.mono fun j =>
    (edgeOrder_length _).le.trans (card_edges_le _)
  have hsession : PolynomialOn z (fun j => P.senderCoins j.1 + 3 * P.rounds j.1 + 2) :=
    (((PolynomialOn.constant z 3).mul hp).add hz (.constant z 2)).mono (by intro; omega)
  have hcount := (((PolynomialOn.constant z 6).add hz (hn.mul (hrank.add hz (.constant z 1)))).add hz hh).add hz
    (hedge.mul hsession)
  obtain ⟨c,k,hc⟩ := hcount
  exact ⟨c,k,fun n h d => (forward_length P n h).le.trans (hc (n,h,d))⟩

/-- A round's public parameters and private dimension. It carries no reference, witness or
    concrete adaptive history. -/
structure Round where
  n : ℕ
  h : ℕ
  graph : Graph h
  d : ℕ
  i : Fin (logSquaredRounds n)

def Round.size (J : Round) : ℕ := SimulatorCost.size J.n J.h J.d

abbrev Round.instrument (J : Round) (A : NativePrograms) (P : BitProtocol) (V : A.Verifier) :=
  A.matchedInstrument V P J.n J.h J.graph J.d J.i

abbrev Primitive (P : BitProtocol) (J : Round) (workspace : ℕ) :=
  ForwardOp P J.n J.h ⊕ PhaseOp (Nat.clog 2 workspace)

def resourceSize (P : BitProtocol) (J : Round) (allocation : ForwardOp P J.n J.h → ℕ) : ℕ :=
  J.size + ((forward P J.n J.h).map allocation).sum

private def assemble {Ξ : Type} {G w} (code : Ξ → List (Step G w)) (l : List Ξ) : List (Step G w) :=
  l.flatMap code

def interpret {Ξ : Type} {w} (action : Ξ → Operator w) : List Ξ → Operator w
  | [] => 1
  | op :: rest => interpret action rest * action op

private theorem interpret_assemble {Ξ : Type} {G w} (code : Ξ → List (Step G w))
    (action : Ξ → Operator w) (denotes : ∀ op, run (code op) = action op) (l : List Ξ) :
    run (assemble code l) = interpret action l := by
  induction l with
  | nil => rfl
  | cons op rest ih =>
    change run (code op ++ assemble code rest) = interpret action rest * action op
    rw [run_append, ih, denotes]

/-- The physical work register, blank basis state, match flag, and final readout. -/
structure Layout (d : ℕ) where
  workspace : ℕ
  zero : Fin workspace
  matchFlag : Fin (d * workspace) → Bool
  finish : OutputChannel.Channel (d * workspace) d

namespace Layout

variable {d : ℕ} (L : Layout d)

theorem workspace_pos : 0 < L.workspace := Nat.zero_lt_of_lt L.zero.isLt

def circuit (U : unitaryGroup (Fin (d * L.workspace)) ℂ) : RewindCircuit.Circuit d where
  workspace := L.workspace
  zero := L.zero
  dilation := U
  matchFlag := L.matchFlag
  finish := L.finish

def zeroInput : RewindCircuit.Rect d (d * L.workspace) := (L.circuit 1).Z

def projector : Operator (d * L.workspace) := (L.circuit 1).M

def matchAction : Operator (d * L.workspace) := 1 + (Complex.I - 1) • L.projector

def blankAction : Operator (d * L.workspace) := 1 + (Complex.I - 1) • (L.zeroInput * L.zeroInputᴴ)

def matchKraus (F : RewindCircuit.Rect d (d * L.workspace)) (j : Fin L.finish.rank) : Operator d :=
  L.finish.kraus j * (L.projector * F)

/-- Select the matching part of the initialized action, then run the physical output channel
    on the private registers and leave the reference untouched. -/
def readMatch {r : ℕ} (F : RewindCircuit.Rect d (d * L.workspace))
    (ρ : Operator (d*r)) : Operator (d*r) :=
  KrausEquality.flattenedAction (L.matchKraus F) ρ

theorem circuit_matchedOutput {r : ℕ} (U : unitaryGroup (Fin (d * L.workspace)) ℂ)
    (ρ : Operator (d*r)) :
    (L.circuit U).matchedOutput (r := r) ρ = L.readMatch (r := r) (U.val * L.zeroInput) ρ :=
  KrausEquality.matchedOutput_kraus (L.circuit U) ρ

/-- Private matrix units suffice to check the semantic premise for every reference state. -/
theorem readMatch_eq_branch_of_matrixUnits {r : ℕ} (F : RewindCircuit.Rect d (d * L.workspace))
    (I : ClassicalInteraction.Instrument Bool d)
    (same : ∀ i j, KrausEquality.privateAction (L.matchKraus F) (Matrix.single i j 1) =
      KrausEquality.privateAction (I.kraus true) (Matrix.single i j 1))
    (ρ : ClassicalInteraction.JointOperator d r) :
    L.readMatch (r := r) F (ClassicalInteraction.jointToOperator ρ) =
      ClassicalInteraction.jointToOperator (I.branch true ρ) := by
  unfold readMatch
  rw [KrausEquality.flattened_eq_of_matrixUnits (L.matchKraus F) (I.kraus true) same,
    KrausEquality.flattenedAction_joint]
  rfl

end Layout

/-- Uniform primitive backend. Each slot generates code on wire data and has a separate gate
    denotation and budget. The match law identifies the resulting initialized computation and
    physical readout with the abstract measured branch. Allocation counts cover the physical
    workspace and bounds on each operation's input footprint. -/
structure Backend (A : NativePrograms) (G : GateSet) (P : BitProtocol) where
  protocol : ProtocolPolynomial P
  allocation : ∀ (_ : A.Verifier) (J : Round), ForwardOp P J.n J.h → ℕ
  allocation_bound : ∀ V, ∃ c k : ℕ, ∀ J op, allocation V J op ≤ c * J.size ^ k
  layout : ∀ (_ : A.Verifier) (J : Round), Layout J.d
  workspace_bound : ∀ V J, Nat.clog 2 (layout V J).workspace ≤ resourceSize P J (allocation V J)
  gates : ∀ V J, Primitive P J (layout V J).workspace → List (Step G (J.d * (layout V J).workspace))
  action : ∀ V J, Primitive P J (layout V J).workspace → Operator (J.d * (layout V J).workspace)
  denotes : ∀ V J op, run (gates V J op) = action V J op
  generate : ∀ V J, Primitive P J (layout V J).workspace → ℕ
  primitive_bound : ∀ V, ∃ c k : ℕ, ∀ J op,
    (gates V J op).length + generate V J op ≤ c * resourceSize P J (allocation V J) ^ k
  other : A.Verifier → Round → ℕ
  other_bound : ∀ V, ∃ c k : ℕ, ∀ J, other V J ≤ c * resourceSize P J (allocation V J) ^ k
  matched_semantics : ∀ V J r (ρ : ClassicalInteraction.JointOperator J.d r),
    let L := layout V J
    L.readMatch (r := r) (interpret (action V J) ((forward P J.n J.h).map Sum.inl) * L.zeroInput)
        (ClassicalInteraction.jointToOperator ρ) =
      ClassicalInteraction.jointToOperator ((J.instrument A P V).branch true ρ)
  match_semantics : ∀ V J, interpret (action V J) [Sum.inr .phaseMatch] =
    (layout V J).matchAction
  zero_semantics : ∀ V J, interpret (action V J)
    ((zeroPhase (Nat.clog 2 (layout V J).workspace)).map Sum.inr) = (layout V J).blankAction

namespace Backend

variable {A : NativePrograms} {G : GateSet} {P : BitProtocol} (B : Backend A G P)

private def forwardOps (V : A.Verifier) (J : Round) : List (Primitive P J (B.layout V J).workspace) :=
  (forward P J.n J.h).map Sum.inl

private def matchOps (V : A.Verifier) (J : Round) : List (Primitive P J (B.layout V J).workspace) :=
  [Sum.inr .phaseMatch]

private def zeroOps (V : A.Verifier) (J : Round) : List (Primitive P J (B.layout V J).workspace) :=
  (zeroPhase (Nat.clog 2 (B.layout V J).workspace)).map Sum.inr

private def operations (V : A.Verifier) (J : Round) : List (Primitive P J (B.layout V J).workspace) :=
  B.forwardOps V J ++ B.matchOps V J ++ B.zeroOps V J

private def dilationWord (V : A.Verifier) (J : Round) :=
  assemble (B.gates V J) (B.forwardOps V J)

private def matchWord (V : A.Verifier) (J : Round) := assemble (B.gates V J) (B.matchOps V J)

private def zeroWord (V : A.Verifier) (J : Round) :=
  assemble (B.gates V J) (B.zeroOps V J)

private def unitary (V : A.Verifier) (J : Round) : unitaryGroup (Fin (J.d * (B.layout V J).workspace)) ℂ :=
  ⟨run (B.dilationWord V J), mem_unitaryGroup_iff.mpr (run_unitary _)⟩

def physical (V : A.Verifier) (J : Round) : RewindCircuit.Circuit J.d :=
  (B.layout V J).circuit (B.unitary V J)

theorem physical_matched (V : A.Verifier) (J : Round) {r : ℕ}
    (ρ : ClassicalInteraction.JointOperator J.d r) :
    (B.physical V J).matchedOutput (r := r) (ClassicalInteraction.jointToOperator ρ) =
      ClassicalInteraction.jointToOperator ((J.instrument A P V).branch true ρ) := by
  rw [physical, Layout.circuit_matchedOutput]
  change (B.layout V J).readMatch (r := r)
    (run (assemble (B.gates V J) (B.forwardOps V J)) * (B.layout V J).zeroInput)
    (ClassicalInteraction.jointToOperator ρ) = _
  rw [interpret_assemble _ _ (B.denotes V J)]
  exact B.matched_semantics V J r ρ

/-- The configured protocol runs the generated forward unitary. The universal dilation
    interface uses the finite denotation at other protocols. -/
def faithfulDilation : A.FaithfulDilation := by
  classical
  let round (V : A.Verifier) (Q : BitProtocol) (n h : ℕ) (graph : Graph h) (d : ℕ)
      (i : Fin (logSquaredRounds n)) : RewindCircuit.Circuit d :=
    if Q = P then B.physical V ⟨n,h,graph,d,i⟩ else A.canonicalDilation.round V Q n h graph d i
  refine ⟨round, ?_⟩
  intro V Q n h graph d i r ρ
  by_cases he : Q = P
  · subst Q
    simpa only [round, ite_eq_left rfl, Round.instrument] using B.physical_matched V ⟨n,h,graph,d,i⟩ ρ
  · simpa only [round, ite_eq_right he] using A.canonicalDilation.matched V Q n h graph d i r ρ

private theorem physical_eq (V : A.Verifier) (J : Round) :
    B.faithfulDilation.round V P J.n J.h J.graph J.d J.i = B.physical V J := by
  cases J
  simp [faithfulDilation]

private def physicalCode (V : A.Verifier) (J : Round) : Code G (B.physical V J) where
  dilation := B.dilationWord V J
  matchPhase := B.matchWord V J
  zeroPhase := B.zeroWord V J
  forward_eq := rfl
  match_eq := (interpret_assemble _ _ (B.denotes V J) _).trans (B.match_semantics V J)
  zero_eq := (interpret_assemble _ _ (B.denotes V J) _).trans (B.zero_semantics V J)

/-- The gate word whose rewind semantics is used by the native implementation. -/
def code (V : A.Verifier) (J : Round) : Code G (B.faithfulDilation.round V P J.n J.h J.graph J.d J.i) :=
  (B.physical_eq V J).symm ▸ B.physicalCode V J

private theorem mapSum_le {Ξ : Type} (l : List Ξ) (f : Ξ → ℕ) (c : ℕ) (h : ∀ x, f x ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simpa only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm c] using
      Nat.add_le_add (h a) ih

private theorem assemble_length {Ξ : Type} {w} (gates : Ξ → List (Step G w)) (l : List Ξ) :
    (assemble gates l).length = (l.map (fun op => (gates op).length)).sum := by
  induction l with
  | nil => rfl
  | cons op rest ih =>
    change (gates op ++ assemble gates rest).length = (gates op).length + (rest.map _).sum
    rw [List.length_append, ih]

private theorem mapSum_add {Ξ : Type} (l : List Ξ) (a b : Ξ → ℕ) :
    (l.map (fun op => a op + b op)).sum = (l.map a).sum + (l.map b).sum := by
  induction l with
  | nil => simp
  | cons op rest ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem resources_poly (V : A.Verifier) :
    PolynomialOn Round.size (fun J => resourceSize P J (B.allocation V J)) := by
  obtain ⟨c,k,hc⟩ := B.allocation_bound V
  obtain ⟨m,l,hm⟩ := forward_length_poly P B.protocol
  have listPoly : PolynomialOn Round.size (fun J => (forward P J.n J.h).length) :=
    ⟨m,l,fun J => hm J.n J.h J.d⟩
  have localPoly : PolynomialOn Round.size (fun J => c * J.size ^ k) := ⟨c,k,fun _ => le_rfl⟩
  exact (PolynomialOn.self _).add (fun J => size_pos ..) ((listPoly.mul localPoly).mono fun J =>
    mapSum_le _ _ _ (hc J))

/-- Polynomially many qubits suffice for the private input and the backend's padded record
    workspace on each round. -/
theorem register_polynomial (V : A.Verifier) :
    ∃ c k : ℕ, ∀ J : Round, Nat.clog 2 (J.d * (B.layout V J).workspace) ≤ c * J.size ^ k := by
  have hprivate : PolynomialOn Round.size (fun J => Nat.clog 2 J.d) :=
    (PolynomialOn.self _).mono (by intro J; unfold Round.size SimulatorCost.size; omega)
  exact (hprivate.add (fun _ => size_pos ..) ((B.resources_poly V).mono (B.workspace_bound V))).mono
    fun J => by
      apply Nat.clog_le_of_le_pow
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.le_pow_clog Nat.one_lt_two _) (Nat.le_pow_clog Nat.one_lt_two _)

private theorem operations_poly (V : A.Verifier) :
    PolynomialOn Round.size (fun J => (B.operations V J).length) := by
  obtain ⟨m,l,hm⟩ := forward_length_poly P B.protocol
  have hz (J : Round) : 1 ≤ J.size := size_pos ..
  have listPoly : PolynomialOn Round.size (fun J => (forward P J.n J.h).length) :=
    ⟨m,l,fun J => hm J.n J.h J.d⟩
  have workPoly := (B.resources_poly V).mono (B.workspace_bound V)
  have total := ((listPoly.add hz (PolynomialOn.constant _ 1)).add hz
    (((PolynomialOn.constant _ 2).mul workPoly).add hz (PolynomialOn.constant _ 1)))
  apply total.mono
  intro J
  simp only [operations, forwardOps, matchOps, zeroOps, List.length_append, List.length_map,
    List.length_cons, List.length_nil, zeroPhase_length]
  exact le_rfl

/-- Non-repeated round costs include generating every local gate block. The backend's other
    cost accounts for initialization, output processing and machine control outside the word. -/
def overhead (V : A.Verifier) (J : Round) : ℕ :=
  B.other V J + ((B.operations V J).map (B.generate V J)).sum

private theorem costBound (V : A.Verifier) : PolynomialOn Round.size (fun J =>
    B.overhead V J + (B.code V J).dilation.length + (B.code V J).matchPhase.length +
      (B.code V J).zeroPhase.length) := by
  obtain ⟨c,k,hc⟩ := B.primitive_bound V
  have budget : PolynomialOn Round.size (fun J => c * resourceSize P J (B.allocation V J) ^ k) :=
    (B.resources_poly V).compose ⟨c,k,fun _ => le_rfl⟩
  have other : PolynomialOn Round.size (B.other V) := (B.resources_poly V).compose (B.other_bound V)
  apply (other.add (fun _ => size_pos ..) ((B.operations_poly V).mul budget)).mono
  intro J
  let ob := B.operations V J
  let f (op : Primitive P J (B.layout V J).workspace) := (B.gates V J op).length
  let gen := B.generate V J
  have transported {C C' : RewindCircuit.Circuit J.d} (h : C = C') (K : Code G C) :
      let L : Code G C' := h ▸ K
      L.dilation.length + L.matchPhase.length + L.zeroPhase.length =
        K.dilation.length + K.matchPhase.length + K.zeroPhase.length := by cases h; rfl
  have hcode := transported (B.physical_eq V J).symm (B.physicalCode V J)
  have hlength : (B.physicalCode V J).dilation.length + (B.physicalCode V J).matchPhase.length +
      (B.physicalCode V J).zeroPhase.length = (ob.map f).sum := by
    simp only [physicalCode, dilationWord, matchWord, zeroWord, ob, operations,
      List.map_append, List.sum_append, f]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (assemble_length (B.gates V J) (B.forwardOps V J))
      (assemble_length (B.gates V J) (B.matchOps V J))) (assemble_length (B.gates V J) (B.zeroOps V J))
  have hsum : (ob.map f).sum + (ob.map gen).sum ≤ ob.length * (c * resourceSize P J (B.allocation V J) ^ k) := by
    rw [← mapSum_add]
    exact mapSum_le _ _ _ (hc J)
  change (B.code V J).dilation.length + (B.code V J).matchPhase.length + (B.code V J).zeroPhase.length = _ at hcode
  change B.other V J + (ob.map gen).sum + _ + _ + _ ≤ B.other V J + ob.length * _
  omega

/-- Count the generated rewind word and all other supplied machine operations across rounds. -/
def clock (V : A.Verifier) (n h : ℕ) (graph : Graph h) (d : ℕ) : ℕ :=
  ∑ i : Fin (logSquaredRounds n), (B.overhead V ⟨n,h,graph,d,i⟩ + (B.code V ⟨n,h,graph,d,i⟩).word.length)

/-- Accounting for the same physical dilation whose output realizes the measured instrument. -/
def accounting : SimulatorCost.Accounting (Verifier := A.Verifier) (Simulator := A.Verifier) G id
    (fun V n h graph d i => B.faithfulDilation.round V P n h graph d i) where
  code V n h graph d i := B.code V ⟨n,h,graph,d,i⟩
  overhead V n h graph d i := B.overhead V ⟨n,h,graph,d,i⟩
  clock := B.clock
  bounds V := by
    obtain ⟨c,k,h⟩ := B.costBound V
    exact ⟨c,k,fun n h' graph d i => h ⟨n,h',graph,d,i⟩⟩
  counts _ _ _ _ _ := le_rfl

theorem polynomial : SimulatorCost.Polynomial (id : A.Verifier → A.Verifier) B.clock :=
  B.accounting.polynomial

/-- An external machine clock can use the compiled tally when its execution is bounded by
    the charged gate generation, gate word and surrounding machine operations. -/
def accountingFor (actual : A.Verifier → (n h : ℕ) → Graph h → ℕ → ℕ)
    (executes : ∀ V n h graph d, actual V n h graph d ≤ B.clock V n h graph d) :
    SimulatorCost.Accounting (Verifier := A.Verifier) (Simulator := A.Verifier) G id
      (fun V n h graph d i => B.faithfulDilation.round V P n h graph d i) :=
  { B.accounting with clock := actual, counts := executes }

theorem polynomialFor (actual : A.Verifier → (n h : ℕ) → Graph h → ℕ → ℕ)
    (executes : ∀ V n h graph d, actual V n h graph d ≤ B.clock V n h graph d) :
    SimulatorCost.Polynomial (id : A.Verifier → A.Verifier) actual :=
  (B.accountingFor actual executes).polynomial

end Backend

end
end OwfCommit.GuessCircuitCost
