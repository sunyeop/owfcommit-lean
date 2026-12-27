import OwfCommit.Arguments.Provers.ReachableRows

/-! Canonical binary addresses for the classical rows of a running
graph-opening sender. The decoder only needs a codec for native control. -/
namespace OwfCommit.NPRowCodec

open ArgumentReduction HamiltonianProtocol NPReachableRows
open scoped BigOperators

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open private OwfCommit.GraphWire.edgeVector OwfCommit.GraphWire.restoreEdges
  OwfCommit.GraphWire.restoreEdges_edgeVector from OwfCommit.Arguments.Graph.GraphWire

/-- The original native control type can be abstract. Its bit encoding is
the one representation supplied by the caller. -/
structure ControlCodec (C : Type) where
  encode : C → Message
  decode : Message → Option C
  left_inv : ∀ c, decode (encode c) = some c

private def bitWord (b : Bool) : Message := [b]

private def parseBit : Message → Option (Bool × Message)
  | [] => none
  | b :: rest => some (b,rest)

@[simp] private theorem parseBit_append (b : Bool) (tail : Message) :
    parseBit (bitWord b ++ tail) = some (b,tail) := rfl

private def unary (n : ℕ) : Message := List.replicate n true ++ [false]

private def natBits : ℕ → ℕ → Message
  | 0, _ => []
  | w+1, x => decide (2^w ≤ x) :: natBits w (x % 2^w)

private def parseDigits : ℕ → Message → Option (ℕ × Message)
  | 0, input => some (0,input)
  | _+1, [] => none
  | w+1, b :: input => do
    let (x,rest) ← parseDigits w input
    pure ((if b then 2^w else 0)+x,rest)

private theorem parseDigits_append (w x : ℕ) (fit : x < 2^w) (tail : Message) :
    parseDigits w (natBits w x ++ tail) = some (x,tail) := by
  induction w generalizing x with
  | zero =>
    have zero : x = 0 := by simpa using fit
    simp [natBits,parseDigits,zero]
  | succ w ih =>
    have parsed := ih (x % 2^w) (Nat.mod_lt _ (by positivity))
    have recover : (if 2^w ≤ x then 2^w else 0) + x % 2^w = x := by
      rw [pow_succ] at fit
      by_cases top : 2^w ≤ x
      · have small : x - 2^w < 2^w := by omega
        have reduced := (Nat.mod_eq_sub_mod top).trans (Nat.mod_eq_of_lt small)
        simp only [top,ite_true,reduced]
        omega
      · simp [top,Nat.mod_eq_of_lt (Nat.lt_of_not_ge top)]
    simp [natBits,parseDigits,parsed,recover]

@[simp] private theorem natBits_length (w x : ℕ) : (natBits w x).length = w := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih => simp [natBits,ih]

/-- A natural number uses its minimal available binary width, prefixed
by that width in unary. The number itself is never written in unary. -/
def encodeNat (x : ℕ) : Message :=
  let w := Nat.clog 2 (x+1)
  unary w ++ natBits w x

def parseNat (input : Message) : Option (ℕ × Message) := do
  let (w,rest) ← GraphWire.readUnary input
  parseDigits w rest

theorem parseNat_append (x : ℕ) (tail : Message) : parseNat (encodeNat x ++ tail) = some (x,tail) := by
  have fit := (Nat.lt_succ_self x).trans_le (Nat.le_pow_clog (by decide : 1 < 2) (x+1))
  simp [parseNat,encodeNat,unary,List.append_assoc,parseDigits_append _ _ fit]

private theorem bitVector_length {k : ℕ} (b : Fin k → Bool) :
    (GraphWire.encodeVector bitWord b).length = k := by
  simp [GraphWire.encodeVector_length,bitWord]

@[simp] theorem encodeNat_length (x : ℕ) : (encodeNat x).length = 2*Nat.clog 2 (x+1)+1 := by
  simp only [encodeNat,unary,List.length_append,List.length_replicate,List.length_singleton,natBits_length]
  omega

/-- Turn a native natural-valued control representation into a bit codec. -/
def ControlCodec.ofNat {C : Type} (encode : C → ℕ) (decode : ℕ → Option C)
    (left_inv : ∀ c, decode (encode c) = some c) : ControlCodec C where
  encode c := encodeNat (encode c)
  decode word := match parseNat word with
    | some (value,[]) => decode value
    | _ => none
  left_inv c := by
    have parsed := parseNat_append (encode c) []
    rw [List.append_nil] at parsed
    simp [parsed,left_inv c]

private def exchanges : Transcript → Message
  | [] => []
  | (sent,reply) :: rest => GraphWire.frame sent ++ GraphWire.frame reply ++ exchanges rest

private def parseExchanges : ℕ → Message → Option (Transcript × Message)
  | 0,input => some ([],input)
  | k+1,input => do
    let (sent,rest) ← GraphWire.parseFrame input
    let (reply,rest) ← GraphWire.parseFrame rest
    let (ts,rest) ← parseExchanges k rest
    pure ((sent,reply) :: ts,rest)

private theorem parseExchanges_append (t : Transcript) (tail : Message) :
    parseExchanges t.length (exchanges t ++ tail) = some (t,tail) := by
  induction t with
  | nil => rfl
  | cons e ts ih =>
    rcases e with ⟨sent,reply⟩
    simp [exchanges,parseExchanges,List.append_assoc,ih]

private theorem exchanges_min_length (t : Transcript) : 2*t.length ≤ (exchanges t).length := by
  induction t with
  | nil => simp [exchanges]
  | cons pair ts ih =>
    rcases pair with ⟨sent,reply⟩
    simp only [exchanges,List.length_append,GraphWire.frame_length,List.length_cons]
    omega

def encodeTranscript (t : Transcript) : Message := encodeNat t.length ++ exchanges t

def parseTranscript (word : Message) : Option (Transcript × Message) := do
  let (k,rest) ← parseNat word
  if 2*k ≤ rest.length then parseExchanges k rest else none

theorem parseTranscript_append (t : Transcript) (tail : Message) :
    parseTranscript (encodeTranscript t ++ tail) = some (t,tail) := by
  have fit : 2*t.length ≤ (exchanges t ++ tail).length := by
    rw [List.length_append]
    exact (exchanges_min_length t).trans (Nat.le_add_right _ _)
  simp only [List.length_append] at fit
  simp [parseTranscript,encodeTranscript,List.append_assoc,parseNat_append,parseExchanges_append,fit]

/-- Every exchange consumes at least two frame tags. Reject an
infeasible count before entering the recursive transcript decoder. -/
theorem parseTranscript_short {word rest : Message} {k : ℕ}
    (header : parseNat word = some (k,rest)) (short : rest.length < 2*k) :
    parseTranscript word = none := by
  simp [parseTranscript,header,Nat.not_le_of_gt short]

/-- The number of undirected edges, computed without building the
lexicographic list. -/
def edgeCount (h : ℕ) : ℕ := h*(h-1)/2

theorem edgeCount_eq (h : ℕ) : edgeCount h = (edgeOrder h).length := by
  rw [ProtocolCost.edgeOrder_length,ProtocolCost.card_edges,Nat.choose_two_right]
  rfl

def parseTables (h : ℕ) (input : Message) : Option (Graph h × Commitments h × Message) :=
  if edgeCount h ≤ input.length then do
    let (graph,rest) ← GraphWire.parseVector parseBit (edgeOrder h).length input
    let (commitments,rest) ← GraphWire.parseVector parseTranscript (edgeOrder h).length rest
    pure (OwfCommit.GraphWire.restoreEdges graph,OwfCommit.GraphWire.restoreEdges commitments,rest)
  else none

/-- A short input is rejected before evaluating the edge table. -/
theorem parseTables_short (h : ℕ) (word : Message) (short : word.length < edgeCount h) :
    parseTables h word = none := by
  simp [parseTables,Nat.not_le_of_gt short]

private theorem parseTables_append {h : ℕ} (G : Graph h) (t : Commitments h) (tail : Message) :
    parseTables h (GraphWire.encodeVector bitWord (OwfCommit.GraphWire.edgeVector G) ++
      (GraphWire.encodeVector encodeTranscript (OwfCommit.GraphWire.edgeVector t) ++ tail)) = some (G,t,tail) := by
  have fit : edgeCount h ≤
      (GraphWire.encodeVector bitWord (OwfCommit.GraphWire.edgeVector G) ++
        (GraphWire.encodeVector encodeTranscript (OwfCommit.GraphWire.edgeVector t) ++ tail)).length := by
    rw [edgeCount_eq,List.length_append,bitVector_length]
    exact Nat.le_add_right _ _
  simp only [List.length_append] at fit
  simp [parseTables,fit,GraphWire.parseVector_append bitWord parseBit parseBit_append,
    GraphWire.parseVector_append encodeTranscript parseTranscript parseTranscript_append,
    OwfCommit.GraphWire.restoreEdges_edgeVector]

/-- Store the graph adjacency and the commitments in the protocol's
lexicographic edge order, once each. -/
def encode {C : Type} (ctrl : ControlCodec C) (row : Row C) : Message :=
  GraphWire.frame row.statement ++ encodeNat row.graph.vertices ++
    encodeNat row.repetition ++ encodeNat row.dim ++
    GraphWire.encodeVector bitWord (OwfCommit.GraphWire.edgeVector row.graph.graph) ++
    GraphWire.encodeVector encodeTranscript (OwfCommit.GraphWire.edgeVector row.commitments) ++
    GraphWire.frame (ctrl.encode row.control)

def parse {C : Type} (ctrl : ControlCodec C) (input : Message) : Option (Row C × Message) := do
  let (statement,rest) ← GraphWire.parseFrame input
  let (vertices,rest) ← parseNat rest
  let (repetition,rest) ← parseNat rest
  let (dim,rest) ← parseNat rest
  let (graph,commitments,rest) ← parseTables vertices rest
  let (controlWord,rest) ← GraphWire.parseFrame rest
  let control ← ctrl.decode controlWord
  pure (⟨statement,⟨vertices,graph⟩,repetition,commitments,control,dim⟩,rest)

theorem parse_append {C : Type} (ctrl : ControlCodec C) (row : Row C) (tail : Message) :
    parse ctrl (encode ctrl row ++ tail) = some (row,tail) := by
  obtain ⟨statement,⟨h,graph⟩,repetition,commitments,control,dim⟩ := row
  simp [parse,encode,List.append_assoc,parseNat_append,parseTables_append,ctrl.left_inv]

theorem parse_short_tables {C : Type} (ctrl : ControlCodec C) (statement : Message)
    (vertices repetition dim : ℕ) (rest : Message) (short : rest.length < edgeCount vertices) :
    parse ctrl (GraphWire.frame statement ++ encodeNat vertices ++ encodeNat repetition ++
      encodeNat dim ++ rest) = none := by
  simp [parse,List.append_assoc,parseNat_append,parseTables_short vertices rest short]

/-- Decode complete canonical rows. Nonminimal binary fields, trailing
bits and alternative control spellings are rejected by re-encoding. -/
def decode {C : Type} (ctrl : ControlCodec C) (word : Message) : Option (Row C) :=
  match parse ctrl word with
  | some (row,[]) => if encode ctrl row = word then some row else none
  | _ => none

theorem decode_short_tables {C : Type} (ctrl : ControlCodec C) (statement : Message)
    (vertices repetition dim : ℕ) (rest : Message) (short : rest.length < edgeCount vertices) :
    decode ctrl (GraphWire.frame statement ++ encodeNat vertices ++ encodeNat repetition ++
      encodeNat dim ++ rest) = none := by
  rw [decode,parse_short_tables ctrl statement vertices repetition dim rest short]

@[simp] theorem decode_encode {C : Type} (ctrl : ControlCodec C) (row : Row C) :
    decode ctrl (encode ctrl row) = some row := by
  have parsed := parse_append ctrl row []
  rw [List.append_nil] at parsed
  simp [decode,parsed]

theorem decode_eq_some {C : Type} (ctrl : ControlCodec C) {word : Message} {row : Row C} :
    decode ctrl word = some row ↔ word = encode ctrl row := by
  constructor
  · intro accepted
    unfold decode at accepted
    split at accepted
    next candidate parsed =>
      split at accepted
      · obtain rfl := Option.some.inj accepted
        symm
        assumption
      · contradiction
    next => contradiction
  · rintro rfl
    exact decode_encode ctrl row

theorem encode_injective {C : Type} (ctrl : ControlCodec C) : Function.Injective (encode ctrl) := by
  intro a b same
  exact Option.some.inj (by simpa only [decode_encode] using congrArg (decode ctrl) same)

/-- The computable code as an embedding for a bounded address space. -/
def address {C : Type} (ctrl : ControlCodec C) : Row C ↪ Message :=
  ⟨encode ctrl,encode_injective ctrl⟩

private theorem exchanges_bound (t : Transcript) (w : ℕ)
    (fits : ∀ pair ∈ t, pair.1.length ≤ w ∧ pair.2.length ≤ w) :
    (exchanges t).length ≤ t.length * (4*w+2) := by
  induction t with
  | nil => simp [exchanges]
  | cons pair ts ih =>
    obtain ⟨sent,reply⟩ := fits pair (List.mem_cons_self ..)
    have rest := ih (fun x hx => fits x (List.mem_cons_of_mem _ hx))
    obtain ⟨m,r⟩ := pair
    change m.length ≤ w at sent
    change r.length ≤ w at reply
    have pairBound : (2*m.length+1)+(2*r.length+1) ≤ 4*w+2 := by omega
    simp only [exchanges,List.length_append,GraphWire.frame_length,List.length_cons]
    rw [Nat.succ_mul ts.length (4*w+2)]
    simpa only [Nat.add_assoc] using (Nat.add_le_add pairBound rest).trans_eq (Nat.add_comm ..)

private theorem binary_width_le {a b : ℕ} (h : a ≤ b) : Nat.clog 2 (a+1) ≤ Nat.clog 2 (b+1) :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ((Nat.succ_le_succ h).trans (Nat.le_pow_clog (by decide) _))

theorem transcript_bound (t : Transcript) (rounds w : ℕ) (count : t.length ≤ rounds)
    (fits : ∀ pair ∈ t, pair.1.length ≤ w ∧ pair.2.length ≤ w) :
    (encodeTranscript t).length ≤ 2*Nat.clog 2 (rounds+1)+1 + rounds*(4*w+2) := by
  rw [encodeTranscript,List.length_append,encodeNat_length]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (binary_width_le count)) 1)
    ((exchanges_bound t w fits).trans (Nat.mul_le_mul_right _ count))

theorem encode_length {C : Type} (ctrl : ControlCodec C) (row : Row C) :
    (encode ctrl row).length =
      2*row.statement.length+1 + (2*Nat.clog 2 (row.graph.vertices+1)+1) +
      (2*Nat.clog 2 (row.repetition+1)+1) + (2*Nat.clog 2 (row.dim+1)+1) +
      (edgeOrder row.graph.vertices).length + (∑ i : Fin (edgeOrder row.graph.vertices).length,
        (encodeTranscript (row.commitments ((edgeOrder row.graph.vertices).get i))).length) +
      (2*(ctrl.encode row.control).length+1) := by
  simp [encode,GraphWire.encodeVector_length,OwfCommit.GraphWire.edgeVector,bitWord,Nat.add_assoc]

/-- A uniform transcript count and message width give an explicit
quadratic-in-vertices bound for the table portions of the row address. -/
theorem encode_bound {C : Type} (ctrl : ControlCodec C) (row : Row C) (rounds w : ℕ)
    (count : ∀ e, (row.commitments e).length ≤ rounds)
    (fits : ∀ e pair, pair ∈ row.commitments e → pair.1.length ≤ w ∧ pair.2.length ≤ w) :
    (encode ctrl row).length ≤
      2*row.statement.length+1 + (2*Nat.clog 2 (row.graph.vertices+1)+1) +
      (2*Nat.clog 2 (row.repetition+1)+1) + (2*Nat.clog 2 (row.dim+1)+1) +
      row.graph.vertices^2 * (1 + (2*Nat.clog 2 (rounds+1)+1 + rounds*(4*w+2))) +
      (2*(ctrl.encode row.control).length+1) := by
  let h := row.graph.vertices
  let E := (edgeOrder h).length
  let bound := 2*Nat.clog 2 (rounds+1)+1 + rounds*(4*w+2)
  have edges : E ≤ h^2 := (ProtocolCost.edgeOrder_length h).le.trans (ProtocolCost.card_edges_le h)
  have table : (∑ i : Fin E, (encodeTranscript (row.commitments ((edgeOrder h).get i))).length) ≤ E*bound := by
    refine (Finset.sum_le_sum (g := fun _ : Fin E => bound) (fun i _ => ?_)).trans_eq ?_
    · exact transcript_bound _ _ _ (count _) (fits _)
    · simp
  have graph : E + (∑ i : Fin E, (encodeTranscript (row.commitments ((edgeOrder h).get i))).length) ≤
      h^2*(1+bound) := by
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add edges (table.trans (Nat.mul_le_mul_right _ edges))
  let header := 2*row.statement.length+1 + (2*Nat.clog 2 (h+1)+1) +
    (2*Nat.clog 2 (row.repetition+1)+1) + (2*Nat.clog 2 (row.dim+1)+1)
  let ending := 2*(ctrl.encode row.control).length+1
  rw [encode_length]
  change header + E + (∑ i : Fin E, (encodeTranscript (row.commitments ((edgeOrder h).get i))).length) +
      ending ≤ header + h^2*(1+bound) + ending
  rw [Nat.add_assoc header E]
  exact Nat.add_le_add_right (Nat.add_le_add_left graph _) _

end OwfCommit.NPRowCodec
