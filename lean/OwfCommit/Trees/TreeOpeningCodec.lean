import OwfCommit.Commitment.TwoPhaseCommitment

/-! Self-delimiting openings. The second payload is decoded against the
already recorded first tree, and carries only second records and preimages.
Child payloads are concatenated directly in the public order. -/
namespace OwfCommit.TreeOpeningCodec
open HonestOpening TwoPhaseCommitment GraphWire

def unary (n : ℕ) : Message := List.replicate n true ++ [false]
@[simp] theorem unary_append (n : ℕ) (tail : Message) : readUnary (unary n ++ tail) = some (n,tail) := by
  simp [unary,List.append_assoc]

def exchange (e : Message × Message) := frame e.1 ++ frame e.2
def readExchange (input : Message) : Option ((Message × Message) × Message) := do
  let (x,rest) ← parseFrame input
  let (y,tail) ← parseFrame rest
  return ((x,y),tail)

@[simp] theorem readExchange_append (e : Message × Message) (tail : Message) :
    readExchange (exchange e ++ tail) = some (e,tail) := by
  simp [exchange,readExchange,List.append_assoc]

def transcript (t : Transcript) : Message := unary t.length ++ encodeVector exchange t.get
def readTranscript (input : Message) : Option (Transcript × Message) := do
  let (n,rest) ← readUnary input
  let (v,tail) ← parseVector readExchange n rest
  return (List.ofFn v,tail)

@[simp] theorem readTranscript_append (t : Transcript) (tail : Message) :
    readTranscript (transcript t ++ tail) = some (t,tail) := by
  simp [readTranscript,transcript,List.append_assoc,parseVector_append exchange readExchange readExchange_append]

def record (p : NodeRecord) :=
  transcript p.transcript ++ frame p.index ++ frame p.seed ++ unary p.hashLength

def readRecord (input : Message) : Option (NodeRecord × Message) := do
  let (t,r) ← readTranscript input
  let (i,r) ← parseFrame r
  let (s,r) ← parseFrame r
  let (h,r) ← readUnary r
  return (⟨t,i,s,h⟩,r)

@[simp] theorem readRecord_append (p : NodeRecord) (tail : Message) :
    readRecord (record p ++ tail) = some (p,tail) := by
  simp [record,readRecord,List.append_assoc]

def parseChildren {A : Type} : (n : ℕ) → (Fin n → Message → Option (A × Message)) →
    Message → Option ((Fin n → A) × Message)
  | 0, _, rest => some (Fin.elim0,rest)
  | n+1, parsers, input => do
    let (x,r) ← parsers 0 input
    let (xs,r) ← parseChildren n (Fin.tail parsers) r
    return (Fin.cons x xs,r)

theorem parseChildren_append {A : Type} {n : ℕ} (words : Fin n → Message) (result : Fin n → A)
    (parsers : Fin n → Message → Option (A × Message))
    (valid : ∀ i tail, parsers i (words i ++ tail) = some (result i,tail)) (tail : Message) :
    parseChildren n parsers (encodeVector id words ++ tail) = some (result,tail) := by
  induction n with
  | zero => simp [parseChildren,encodeVector,Subsingleton.elim result Fin.elim0]
  | succ n ih =>
    simp only [encodeVector,id_eq,List.append_assoc,parseChildren,valid,bind,Option.bind]
    rw [ih (Fin.tail words) (Fin.tail result) (Fin.tail parsers) (fun i => valid i.succ)]
    simp

def firstEncode : FirstTree → Message
  | .leaf p y => false :: (record p ++ frame y)
  | .parent p ar ch => true :: (record p ++ unary ar ++ encodeVector id (fun i => firstEncode (ch i)))

def readFirst : ℕ → Message → Option (FirstTree × Message)
  | 0, _ | _+1, [] => none
  | _+1, false :: input => do
    let (p,r) ← readRecord input
    let (y,tail) ← parseFrame r
    return (.leaf p y,tail)
  | fuel+1, true :: input => do
    let (p,r) ← readRecord input
    let (ar,r) ← readUnary r
    let (ch,tail) ← parseChildren ar (fun _ => readFirst fuel) r
    return (.parent p ar ch,tail)

theorem readFirst_append (fuel : ℕ) (t : FirstTree) (tail : Message) (room : (firstEncode t).length ≤ fuel) :
    readFirst fuel (firstEncode t ++ tail) = some (t,tail) := by
  induction fuel generalizing t tail with
  | zero => cases t <;> simp [firstEncode] at room
  | succ fuel ih =>
    cases t with
    | leaf p y => simp [firstEncode,readFirst,List.append_assoc]
    | parent p ar ch =>
      have child (i : Fin ar) : (firstEncode (ch i)).length ≤ fuel := by
        simp only [firstEncode,List.length_cons,List.length_append,encodeVector_length,id_eq] at room
        have hi := Finset.single_le_sum (s := Finset.univ)
          (f := fun i : Fin ar => (firstEncode (ch i)).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      simp only [firstEncode,List.cons_append,List.append_assoc,readFirst,readRecord_append,
        unary_append,pure,bind,Option.bind]
      rw [parseChildren_append _ ch (fun _ => readFirst fuel) (fun i rest => ih (ch i) rest (child i))]

def finish {A : Type} : Option (A × Message) → Option A
  | some (value,[]) => some value
  | _ => none

def firstDecode (word : Message) := finish (readFirst word.length word)

@[simp] theorem firstDecode_encode (t : FirstTree) : firstDecode (firstEncode t) = some t := by
  have h := readFirst_append (firstEncode t).length t [] le_rfl
  simp only [List.append_nil] at h
  rw [firstDecode,h]
  rfl

def treeEncode : Tree → Message
  | .leaf _ q _ x => record q ++ frame x
  | .parent _ q _ ch => record q ++ encodeVector id (fun i => treeEncode (ch i))

def readSecond : FirstTree → Message → Option (Tree × Message)
  | .leaf p y, input => do
    let (q,r) ← readRecord input
    let (x,tail) ← parseFrame r
    return (.leaf p q y x,tail)
  | .parent p ar ch, input => do
    let (q,r) ← readRecord input
    let (kids,tail) ← parseChildren ar (fun i => readSecond (ch i)) r
    return (.parent p q ar kids,tail)

theorem readSecond_append (t : Tree) (tail : Message) :
    readSecond (FirstTree.ofTree t) (treeEncode t ++ tail) = some (t,tail) := by
  induction t generalizing tail with
  | leaf p q y x => simp [FirstTree.ofTree,treeEncode,readSecond,List.append_assoc]
  | parent p q ar ch ih =>
    simp only [FirstTree.ofTree,treeEncode,List.append_assoc,readSecond,readRecord_append,
      pure,bind,Option.bind]
    rw [parseChildren_append _ ch _ ih]

def secondDecode (first : FirstTree) (word : Message) : Option Tree := finish (readSecond first word)

@[simp] theorem secondDecode_ofTree (t : Tree) : secondDecode (FirstTree.ofTree t) (treeEncode t) = some t := by
  have h := readSecond_append t []
  simp only [List.append_nil] at h
  rw [secondDecode,h]
  rfl

/-- If a vector of public parsers succeeds, every coordinate came from
a successful call to its own parser, at the corresponding wire position. -/
theorem parseChildren_forall {A : Type} {n : ℕ} {parsers : Fin n → Message → Option (A × Message)}
    {input tail : Message} {out : Fin n → A} (valid : parseChildren n parsers input = some (out,tail))
    (test : Fin n → A → Prop) (localCheck : ∀ i w x rest, parsers i w = some (x,rest) → test i x) :
    ∀ i, test i (out i) := by
  induction n generalizing input tail with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    cases hp : parsers 0 input with
    | none => simp [parseChildren,hp] at valid
    | some pair =>
      obtain ⟨x,r⟩ := pair
      cases hc : parseChildren n (Fin.tail parsers) r with
      | none => simp [parseChildren,hp,hc] at valid
      | some pair =>
        obtain ⟨xs,s⟩ := pair
        simp [parseChildren,hp,hc] at valid
        obtain ⟨rfl,rfl⟩ := valid
        intro i
        refine Fin.cases (localCheck 0 _ _ _ hp) (fun j => ?_) i
        exact ih hc (Fin.tail test) (fun l => localCheck l.succ) j

/-- Every accepted second opening extends the exact recorded first
opening, including all intermediate IH checks and the ordered children. -/
theorem readSecond_projection (f : FirstTree) (w tail : Message) (t : Tree)
    (parsed : readSecond f w = some (t,tail)) : FirstTree.ofTree t = f := by
  induction f generalizing w tail t with
  | leaf p y =>
    cases hq : readRecord w with
    | none => simp [readSecond,hq] at parsed
    | some pair =>
      obtain ⟨q,r⟩ := pair
      cases hx : parseFrame r with
      | none => simp [readSecond,hq,hx] at parsed
      | some pair =>
        obtain ⟨x,s⟩ := pair
        simp [readSecond,hq,hx] at parsed
        obtain ⟨rfl,rfl⟩ := parsed
        rfl
  | parent p ar ch ih =>
    cases hq : readRecord w with
    | none => simp [readSecond,hq] at parsed
    | some pair =>
      obtain ⟨q,r⟩ := pair
      cases hc : parseChildren ar (fun i => readSecond (ch i)) r with
      | none => simp [readSecond,hq,hc] at parsed
      | some pair =>
        obtain ⟨kids,s⟩ := pair
        simp [readSecond,hq,hc] at parsed
        obtain ⟨rfl,rfl⟩ := parsed
        have eq := parseChildren_forall hc (fun i x => FirstTree.ofTree x = ch i)
          (fun i w x rest h => ih i w rest x h)
        exact congrArg (FirstTree.parent p ar) (funext eq)

theorem secondDecode_projection {f : FirstTree} {w : Message} {t : Tree}
    (h : secondDecode f w = some t) : FirstTree.ofTree t = f := by
  cases hp : readSecond f w with
  | none => simp [secondDecode,finish,hp] at h
  | some pair =>
    obtain ⟨tree,rest⟩ := pair
    cases rest with
    | nil =>
      obtain rfl : tree = t := Option.some.inj (by simpa only [secondDecode,hp,finish] using h)
      exact readSecond_projection _ _ _ _ hp
    | cons b r => simp [secondDecode,finish,hp] at h

end OwfCommit.TreeOpeningCodec
