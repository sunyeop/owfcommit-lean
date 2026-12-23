import V19ReversibleTransducerStep

/-! Input and result wiring for the bounded transducer. The result remains
zero when the program has not halted by the public deadline. -/
namespace OwfCommit.V19ReversibleTransducerIO

open TwoPhaseCommitment V19UniformWordMachine V19ReversibleTransducerSemantics
open V19ReversibleTransducerStep
open V19ReversibleTransducerLogic (Test eval)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

private def inputCoord (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2*m) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- The input consists of a validity block followed by a data block. -/
def inputWire (m : ℕ) (i : Fin m) (data : Bool) : Fin (2*m) :=
  inputCoord m (if data then .inr i else .inl i)

def inputCode (m : ℕ) (l : List Bool) : Bits (2*m) := fun j =>
  match (inputCoord m).symm j with
  | .inl i => readCell l i.val false
  | .inr i => readCell l i.val true

@[simp] theorem inputCode_wire (m : ℕ) (l : List Bool) (i : Fin m) (data : Bool) :
    inputCode m l (inputWire m i data) = readCell l i.val data := by
  cases data <;> simp [inputCode,inputWire]

private def on {m : ℕ} : Test m := ⟨[],by simp⟩

private def copy {m : ℕ} (i : Fin m) : Test m := ⟨[(i,true)],by simp⟩

private def andCopy {m : ℕ} (i j : Fin m) (ne : i ≠ j) : Test m :=
  ⟨[(i,true),(j,true)],by simp [ne]⟩

@[simp] private theorem eval_on {m : ℕ} (x : Bits m) : eval [on] x = true := by
  simp [eval,on,Test.eval]

@[simp] private theorem eval_copy {m : ℕ} (x : Bits m) (i : Fin m) : eval [copy i] x = x i := by
  simp [eval,copy,Test.eval]

@[simp] private theorem eval_andCopy {m : ℕ} (x : Bits m) (i j : Fin m) (ne : i ≠ j) :
    eval [andCopy i j ne] x = (x i && x j) := by
  simp [eval,andCopy,Test.eval]

private def initializeWire (P : Program) (m cap : ℕ) : Wire P cap → List (Test (2*m))
  | .inl label => if label = some 0 then [on] else []
  | .inr (.inl k,i,data) =>
    if k = 0 then
      if h : i.val < m then [copy (inputWire m ⟨i.val,h⟩ data)] else []
    else []
  | .inr (.inr _,_,_) => []

/-- Copy the encoded input into stack zero and set the initial program counter. -/
def «initialize» (P : Program) (m cap : ℕ) : Fin (width P cap) → List (Test (2*m)) :=
  initializeWire P m cap ∘ (coord P cap).symm

@[simp] theorem initialize_coord (P : Program) (m cap : ℕ) (w : Wire P cap) :
    «initialize» P m cap (coord P cap w) = initializeWire P m cap w := by simp [«initialize»]

private theorem readCell_outside (l : List Bool) (i : ℕ) (data : Bool) (h : l.length ≤ i) :
    readCell l i data = false := by
  simp [readCell,List.getElem?_eq_none_iff.mpr h]

private theorem bankContents_start (P : Program) (l : List Bool) (k : Stack P) :
    bankContents (Snapshot.start P l) (.inl k) = if k = 0 then l else [] := by
  simp [bankContents,Snapshot.start,Snapshot.ofConfig,Program.start]

theorem initialize_exact (P : Program) (m cap : ℕ) (l : List Bool) (hlen : l.length ≤ m) :
    (fun j => eval («initialize» P m cap j) (inputCode m l)) = encode P cap (Snapshot.start P l) := by
  funext j
  obtain ⟨w,rfl⟩ := (coord P cap).surjective j
  rw [initialize_coord,encode_coord]
  rcases w with label | ⟨bank,i,data⟩
  · by_cases h : label = some 0
    · simp [initializeWire,encodeWire,Snapshot.start,Snapshot.ofConfig,Program.start,h]
    · simp [initializeWire,encodeWire,Snapshot.start,Snapshot.ofConfig,Program.start,h,Ne.symm h,eval]
  · rcases bank with k | _ | _
    · change eval (initializeWire P m cap (.inr (.inl k,i,data))) (inputCode m l) =
        readCell (bankContents (Snapshot.start P l) (.inl k)) i.val data
      rw [bankContents_start]
      by_cases kzero : k = 0
      · by_cases inside : i.val < m
        · simp [initializeWire,kzero,inside]
        · simp [initializeWire,kzero,inside,eval,readCell_outside l i.val data (by omega)]
      · simp [initializeWire,kzero,eval,readCell]
    · simp [initializeWire,encodeWire,bankContents,Snapshot.start,Snapshot.ofConfig,eval,readCell]
    · simp [initializeWire,encodeWire,bankContents,Snapshot.start,Snapshot.ofConfig,eval,readCell]

theorem initialize_count (P : Program) (m cap : ℕ) (j : Fin (width P cap)) :
    («initialize» P m cap j).length ≤ 1 := by
  obtain ⟨w,rfl⟩ := (coord P cap).surjective j
  rw [initialize_coord]
  rcases w with label | ⟨bank,i,data⟩
  · by_cases h : label = some 0 <;> simp [initializeWire,h]
  · rcases bank with k | _
    · by_cases kzero : k = 0 <;> by_cases h : i.val < m <;> simp [initializeWire,kzero,h]
    · simp [initializeWire]

theorem initialize_arity (P : Program) (m cap : ℕ) (j : Fin (width P cap))
    (t : Test (2*m)) (ht : t ∈ «initialize» P m cap j) : t.literals.length ≤ 1 := by
  obtain ⟨w,rfl⟩ := (coord P cap).surjective j
  rw [initialize_coord] at ht
  rcases w with label | ⟨bank,i,data⟩
  · by_cases h : label = some 0 <;> simp_all [initializeWire,on]
  · rcases bank with k | _
    · by_cases kzero : k = 0 <;> by_cases h : i.val < m <;> simp_all [initializeWire,copy]
    · simp [initializeWire] at ht

abbrev resultWidth (cap : ℕ) : ℕ := 1+3*(cap+1)

/-- Status, then validity, data, and unary clock blocks in that order. -/
abbrev ResultWire (cap : ℕ) := Fin 1 ⊕ (Fin 3 × Fin (cap+1))

def resultCoord (cap : ℕ) : ResultWire cap ≃ Fin (resultWidth cap) :=
  (Equiv.sumCongr (Equiv.refl (Fin 1)) finProdFinEquiv).trans finSumFinEquiv

private def resultBit {cap : ℕ} (r : Option Result) (w : ResultWire cap) : Bool :=
  match r,w with
  | none,_ => false
  | some _,.inl _ => true
  | some out,.inr (tag,i) =>
    if tag = 2 then decide (i.val < out.steps)
    else readCell out.output.reverse i.val (decide (tag = 1))

/-- Encode the reverse output and the step count of a completed run. -/
def resultCode (cap : ℕ) (r : Option Result) : Bits (resultWidth cap) :=
  resultBit r ∘ (resultCoord cap).symm

@[simp] theorem resultCode_timeout (cap : ℕ) : resultCode cap none = fun _ => false := rfl

@[simp] theorem resultCode_status (cap : ℕ) (r : Option Result) :
    resultCode cap r (resultCoord cap (.inl 0)) = r.isSome := by cases r <;> simp [resultCode,resultBit]

private def done (P : Program) (cap : ℕ) : Fin (width P cap) := coord P cap (pc none)

private def source (P : Program) {cap : ℕ} (tag : Fin 3) (i : Fin (cap+1)) : Wire P cap :=
  if tag = 2 then cell (clockBank P) i false else cell (outputBank P) i (decide (tag = 1))

private theorem done_ne_source (P : Program) {cap : ℕ} (tag : Fin 3) (i : Fin (cap+1)) :
    done P cap ≠ coord P cap (source P tag i) := by
  intro same
  have h := (coord P cap).injective same
  by_cases htag : tag = 2 <;> simp [source,htag] at h

private def resultWire (P : Program) (cap : ℕ) : ResultWire cap → List (Test (width P cap))
  | .inl _ => [copy (done P cap)]
  | .inr (tag,i) => [andCopy (done P cap) (coord P cap (source P tag i)) (done_ne_source P tag i)]

/-- Gate every result bit on the halt bit, retaining a single status wire. -/
def result (P : Program) (cap : ℕ) : Fin (resultWidth cap) → List (Test (width P cap)) :=
  resultWire P cap ∘ (resultCoord cap).symm

private theorem readCell_clock (n i : ℕ) : readCell (List.replicate n false) i false = decide (i < n) := by
  induction n generalizing i with
  | zero => simp [readCell]
  | succ n ih =>
    cases i with
    | zero => simp [readCell,List.replicate_succ]
    | succ i => simpa [readCell,List.replicate_succ] using ih i

private def decodePrefix : (n : ℕ) → (Fin n → Bool) → (Fin n → Bool) → List Bool
  | 0,_,_ => []
  | n+1,valid,data =>
    if valid 0 then data 0 :: decodePrefix n (valid ∘ Fin.succ) (data ∘ Fin.succ) else []

private theorem decodePrefix_readCell (n : ℕ) (xs : List Bool) (h : xs.length ≤ n) :
    decodePrefix n (fun i => readCell xs i.val false) (fun i => readCell xs i.val true) = xs := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons b xs => simp at h
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      change b :: decodePrefix n (fun i => readCell xs i.val false) (fun i => readCell xs i.val true) = b :: xs
      rw [ih xs (by simpa using h)]

private theorem readCell_clock_data (n i : ℕ) : readCell (List.replicate n false) i true = false := by
  induction n generalizing i with
  | zero => simp [readCell]
  | succ n ih =>
    cases i with
    | zero => simp [readCell,List.replicate_succ]
    | succ i => simpa [readCell,List.replicate_succ] using ih i

/-- Read the two valid prefixes and reverse the stored output into emission order. -/
def decodeResult (cap : ℕ) (bits : Bits (resultWidth cap)) : Option Result :=
  if bits (resultCoord cap (.inl 0)) then
    let lane (tag : Fin 3) (i : Fin (cap+1)) := bits (resultCoord cap (.inr (tag,i)))
    some ⟨(decodePrefix (cap+1) (lane 0) (lane 1)).reverse,
      (decodePrefix (cap+1) (lane 2) (fun _ => false)).length⟩
  else none

@[simp] theorem decodeResult_timeout (cap : ℕ) : decodeResult cap (resultCode cap none) = none := rfl

theorem decodeResult_some (cap : ℕ) (r : Result) (hout : r.output.length ≤ cap+1) (hsteps : r.steps ≤ cap+1) :
    decodeResult cap (resultCode cap (some r)) = some r := by
  have hrev : r.output.reverse.length ≤ cap+1 := by simpa using hout
  have output := decodePrefix_readCell (cap+1) r.output.reverse hrev
  have steps : (decodePrefix (cap+1) (fun i => decide (i.val < r.steps)) (fun _ => false)).length = r.steps := by
    have len : (List.replicate r.steps false).length ≤ cap+1 := by simpa using hsteps
    simpa only [readCell_clock,readCell_clock_data,List.length_replicate] using
      congrArg List.length (decodePrefix_readCell (cap+1) (List.replicate r.steps false) len)
  rw [decodeResult,resultCode_status]
  simp only [Option.isSome_some,ite_true,resultCode,Function.comp_apply,Equiv.symm_apply_apply,resultBit]
  change some ⟨(decodePrefix (cap+1) (fun i => readCell r.output.reverse i.val false)
    (fun i => readCell r.output.reverse i.val true)).reverse,
    (decodePrefix (cap+1) (fun i => decide (i.val < r.steps)) (fun _ => false)).length⟩ = some r
  rw [output,steps,List.reverse_reverse]

/-- Decoding inverts the canonical encoding on every result that fits. -/
theorem decodeResult_resultCode (cap : ℕ) (r : Option Result)
    (hout : ∀ out, r = some out → out.output.length ≤ cap+1)
    (hsteps : ∀ out, r = some out → out.steps ≤ cap+1) : decodeResult cap (resultCode cap r) = r := by
  cases r with
  | none => exact decodeResult_timeout cap
  | some out => exact decodeResult_some cap out (hout out rfl) (hsteps out rfl)

theorem result_exact (P : Program) (cap : ℕ) (s : Snapshot P) :
    (fun j => eval (result P cap j) (encode P cap s)) = resultCode cap s.result := by
  funext j
  obtain ⟨w,rfl⟩ := (resultCoord cap).surjective j
  simp only [result,resultCode,Function.comp_apply,Equiv.symm_apply_apply]
  rcases w with i | ⟨tag,i⟩
  · cases h : s.label <;> simp [resultWire,done,encodeWire,Snapshot.result,resultBit,h]
  · cases h : s.label with
    | some l => simp [resultWire,done,encodeWire,Snapshot.result,resultBit,h]
    | none =>
      by_cases time : tag = 2 <;>
        simp [resultWire,done,source,encodeWire,bankContents,Snapshot.result,resultBit,h,time,readCell_clock]

theorem result_count (P : Program) (cap : ℕ) (j : Fin (resultWidth cap)) :
    (result P cap j).length ≤ 1 := by
  obtain ⟨w,rfl⟩ := (resultCoord cap).surjective j
  rcases w with i | ⟨tag,i⟩ <;> simp [result,resultWire]

theorem result_arity (P : Program) (cap : ℕ) (j : Fin (resultWidth cap))
    (t : Test (width P cap)) (ht : t ∈ result P cap j) : t.literals.length ≤ 2 := by
  obtain ⟨w,rfl⟩ := (resultCoord cap).surjective j
  rcases w with i | ⟨tag,i⟩ <;> simp_all [result,resultWire,copy,andCopy]

end OwfCommit.V19ReversibleTransducerIO
