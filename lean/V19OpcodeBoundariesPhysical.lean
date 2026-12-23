import V19OpcodeBoundariesTable
import V19ReversibleTransducerUncompute

/-! One history register per input bit suffices for a coherent pass through
the fixed boundary table. A copied flag bank survives reversal of the pass. -/
namespace OwfCommit.V19OpcodeBoundariesPhysical

open ClassicalInteraction Matrix SimulatorCost V19FiniteGateSet
open V19OpeningControlledGate (Word)
open V19ReversibleTransducerLogic (Layout Test)
open V19ReversibleTransducerUncompute (Realizes)
open V19OpcodeBoundaries (State)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

def workspace (m : ℕ) : ℕ := (m+1)*16+m+1

theorem workspace_ge_two (m : ℕ) : 2 ≤ workspace m := by unfold workspace; omega

abbrev payloadWidth (q m : ℕ) := q+(m+m)
abbrev width (q m : ℕ) := payloadWidth q m+workspace m

def registers {q m : ℕ} (data : Bits q) (bytes target : Bits m) : Bits (width q m) :=
  Fin.append (Fin.append data (Fin.append bytes target)) (fun _ => false)

private def byte (q m : ℕ) (i : Fin m) : Fin (width q m) :=
  Fin.castAdd (workspace m) (Fin.natAdd q (Fin.castAdd m i))

def flag (q m : ℕ) (i : Fin m) : Fin (width q m) :=
  Fin.castAdd (workspace m) (Fin.natAdd q (Fin.natAdd m i))

private def history (q m : ℕ) (t : Fin (m+1)) (i : Fin 16) : Fin (width q m) :=
  ⟨payloadWidth q m+t.val*16+i.val,by have ht := t.isLt; have hi := i.isLt; simp only [width,workspace]; omega⟩

private def pending (q m : ℕ) (i : Fin m) : Fin (width q m) :=
  ⟨payloadWidth q m+(m+1)*16+i.val,by have := i.isLt; simp only [width,workspace]; omega⟩

private def spare (q m : ℕ) : Fin (width q m) :=
  ⟨payloadWidth q m+(m+1)*16+m,by simp only [width,workspace]; omega⟩

@[simp] private theorem byte_val (q m : ℕ) (i : Fin m) : (byte q m i).val = q+i.val := rfl
@[simp] private theorem flag_val (q m : ℕ) (i : Fin m) : (flag q m i).val = q+m+i.val := by
  change q+(m+i.val) = _
  omega
@[simp] private theorem history_val (q m : ℕ) (t : Fin (m+1)) (i : Fin 16) :
    (history q m t i).val = payloadWidth q m+t.val*16+i.val := rfl
@[simp] private theorem pending_val (q m : ℕ) (i : Fin m) : (pending q m i).val = payloadWidth q m+(m+1)*16+i.val := rfl
@[simp] private theorem spare_val (q m : ℕ) : (spare q m).val = payloadWidth q m+(m+1)*16+m := rfl

private theorem disjoint {q m : ℕ} {x y : Fin (width q m)} (apart : x.val ≠ y.val) : x ≠ y :=
  fun eq => apart (congrArg Fin.val eq)

private theorem history_injective (q m : ℕ) (t : Fin (m+1)) : Function.Injective (history q m t) := by
  intro x y eq
  apply Fin.ext
  have h := congrArg Fin.val eq
  simp only [history_val] at h
  omega

private theorem flag_injective (q m : ℕ) : Function.Injective (flag q m) := by
  intro x y eq
  apply Fin.ext
  have h := congrArg Fin.val eq
  simp only [flag_val] at h
  omega

private theorem pending_injective (q m : ℕ) : Function.Injective (pending q m) := by
  intro x y eq
  apply Fin.ext
  have h := congrArg Fin.val eq
  simp only [pending_val] at h
  omega

private def addLast {a w : ℕ} (old : Fin a → Fin w) (extra : Fin w) (injective : Function.Injective old)
    (distinct : ∀ i, old i ≠ extra) : Fin (a+1) ↪ Fin w where
  toFun := Fin.lastCases extra old
  inj' := by
    intro x y
    refine Fin.lastCases ?_ (fun i => ?_) x <;> refine Fin.lastCases ?_ (fun j => ?_) y
    · simp
    · simpa using fun eq => ((distinct j) eq.symm).elim
    · simpa using fun eq => ((distinct i) eq).elim
    · simpa using fun eq => congrArg Fin.castSucc (injective eq)

@[simp] private theorem addLast_left {a w : ℕ} {old : Fin a → Fin w} {extra : Fin w} {inj disj} (i : Fin a) :
    addLast old extra inj disj i.castSucc = old i := by
  change Fin.lastCases extra old i.castSucc = old i
  exact Fin.lastCases_castSucc _

@[simp] private theorem addLast_right {a w : ℕ} {old : Fin a → Fin w} {extra : Fin w} {inj disj} :
    addLast old extra inj disj (Fin.last a) = extra := by
  change Fin.lastCases extra old (Fin.last a) = extra
  exact Fin.lastCases_last

private def transition (q m : ℕ) (t : Fin m) : Layout (width q m) 17 17 where
  input := addLast (history q m t.castSucc) (byte q m t) (history_injective q m _) fun i =>
    disjoint (by simp only [history_val,Fin.val_castSucc,byte_val,payloadWidth]; have := t.isLt; omega)
  output := addLast (history q m t.succ) (pending q m t) (history_injective q m _) fun i =>
    disjoint (by simp only [history_val,Fin.val_succ,pending_val]; have := t.isLt; have := i.isLt; omega)
  spare := spare q m
  input_ne_output i j := by
    refine Fin.lastCases ?_ (fun k => ?_) i <;> refine Fin.lastCases ?_ (fun l => ?_) j
    all_goals
      simp only [addLast_left,addLast_right]
      apply disjoint
      simp only [byte_val,history_val,pending_val,Fin.val_castSucc,Fin.val_succ,payloadWidth]
      have ht := t.isLt
      try have hk := k.isLt
      try have hl := l.isLt
      omega
  input_ne_spare i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    all_goals
      simp only [addLast_left,addLast_right]
      apply disjoint
      simp only [byte_val,history_val,spare_val,Fin.val_castSucc,payloadWidth]
      have ht := t.isLt
      try have hj := j.isLt
      omega
  output_ne_spare i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    all_goals
      simp only [addLast_left,addLast_right]
      apply disjoint
      simp only [pending_val,history_val,spare_val,Fin.val_succ,payloadWidth]
      have ht := t.isLt
      try have hj := j.isLt
      omega

private def copyLayout (q m : ℕ) : Layout (width q m) m m where
  input := ⟨pending q m,pending_injective q m⟩
  output := ⟨flag q m,flag_injective q m⟩
  spare := spare q m
  input_ne_output i j := by
    change pending q m i ≠ flag q m j
    apply disjoint
    simp only [pending_val,flag_val,payloadWidth]
    have := j.isLt
    omega
  input_ne_spare i := by
    change pending q m i ≠ spare q m
    apply disjoint
    simp only [pending_val,spare_val]
    have := i.isLt
    omega
  output_ne_spare j := by
    change flag q m j ≠ spare q m
    apply disjoint
    simp only [flag_val,spare_val,payloadWidth]
    have := j.isLt
    omega

private def copyTests {m : ℕ} (j : Fin m) : List (Test m) := [⟨[(j,true)],by simp⟩]

private def start (q m : ℕ) := history q m 0 (V19OpcodeBoundariesTable.encode .marker)

private def startWord (q m : ℕ) : Word (width q m) := [stepOf (.x (start q m))]

private def body (q m : ℕ) : (t : ℕ) → t ≤ m → Word (width q m)
  | 0,_ => startWord q m
  | t+1,h => body q m t (by omega) ++ V19ReversibleTransducerLogic.word
      (transition q m ⟨t,by omega⟩) V19OpcodeBoundariesTable.tests

private def values (q m : ℕ) : (t : ℕ) → t ≤ m → Bits (width q m) → Bits (width q m)
  | 0,_ => fun x => Function.update x (start q m) (!(x (start q m)))
  | t+1,h => fun x => V19ReversibleTransducerLogic.apply (transition q m ⟨t,by omega⟩)
      V19OpcodeBoundariesTable.tests (values q m t (by omega) x)

noncomputable def word (q m : ℕ) : Word (width q m) :=
  let build := body q m m le_rfl
  build ++ V19ReversibleTransducerLogic.word (copyLayout q m) copyTests ++ backward build

private theorem body_length (q m t : ℕ) (h : t ≤ m) : (body q m t h).length ≤ 1+16864*t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have each := V19ReversibleTransducerLogic.word_length (transition q m ⟨t,by omega⟩)
      V19OpcodeBoundariesTable.tests 2 V19OpcodeBoundariesTable.literals_bound
    have add : ∑ j : Fin 17, (V19OpcodeBoundariesTable.tests j).length ≤ 17*32 := by
      calc
        _ ≤ ∑ _j : Fin 17, 32 := Finset.sum_le_sum (fun j _ => V19OpcodeBoundariesTable.tests_bound j)
        _ = _ := by simp
    have step : (V19ReversibleTransducerLogic.word (transition q m ⟨t,by omega⟩)
        V19OpcodeBoundariesTable.tests).length ≤ 16864 := each.trans (Nat.mul_le_mul_left _ add)
    simp only [body,List.length_append]
    exact (Nat.add_le_add (ih (by omega)) step).trans (by omega)

theorem word_length (q m : ℕ) : (word q m).length ≤ 2+33738*m := by
  rw [word,V19ReversibleTransducerUncompute.uncompute_length]
  have copy := V19ReversibleTransducerLogic.word_length (copyLayout q m) copyTests 1
    (by intro j t mem; simp [copyTests] at mem; subst t; exact le_rfl)
  have scan := body_length q m m le_rfl
  have count : ∑ j : Fin m, (copyTests j).length = m := by simp [copyTests]
  rw [count] at copy
  omega

noncomputable section
open scoped Classical

private theorem body_entry (q m t : ℕ) (h : t ≤ m) : Realizes (body q m t h) (values q m t h) := by
  induction t with
  | zero =>
    intro a b
    change (1 * step (stepOf (.x (start q m)) false)) (basis _ a) (basis _ b) = _
    rw [Matrix.one_mul,step_forward,x_entry]
    rfl
  | succ t ih =>
    exact V19ReversibleTransducerUncompute.realizes_append (ih (by omega))
      (V19ReversibleTransducerLogic.entry (transition q m ⟨t,by omega⟩) V19OpcodeBoundariesTable.tests)

@[simp] private theorem in_left (q m : ℕ) (t : Fin m) (i : Fin 16) :
    (transition q m t).input i.castSucc = history q m t.castSucc i := by simp only [transition,addLast_left]

@[simp] private theorem in_right (q m : ℕ) (t : Fin m) :
    (transition q m t).input (Fin.last 16) = byte q m t := by simp only [transition,addLast_right]

@[simp] private theorem out_left (q m : ℕ) (t : Fin m) (i : Fin 16) :
    (transition q m t).output i.castSucc = history q m t.succ i := by simp only [transition,addLast_left]

@[simp] private theorem out_right (q m : ℕ) (t : Fin m) :
    (transition q m t).output (Fin.last 16) = pending q m t := by simp only [transition,addLast_right]

@[simp] private theorem get_byte {q m : ℕ} (d : Bits q) (b f : Bits m) (i : Fin m) :
    registers d b f (byte q m i) = b i := by simp [registers,byte,Fin.append_right,Fin.append_left]

@[simp] private theorem get_flag {q m : ℕ} (d : Bits q) (b f : Bits m) (i : Fin m) :
    registers d b f (flag q m i) = f i := by simp only [registers,flag,Fin.append_right,Fin.append_left]

private theorem get_blank {q m : ℕ} (d : Bits q) (b f : Bits m) (i : Fin (width q m))
    (inside : payloadWidth q m ≤ i.val) : registers d b f i = false := by
  let p : Fin (workspace m) := ⟨i.val-payloadWidth q m,by have top := i.isLt; simp only [width] at top; omega⟩
  have hi : i = Fin.natAdd (payloadWidth q m) p := Fin.ext (by simp [p]; omega)
  rw [hi,registers,Fin.append_right]

private theorem stage_width {q m : ℕ} (t : Fin m) (i : Fin 17) :
    payloadWidth q m ≤ ((transition q m t).output i).val := by
  refine Fin.lastCases ?_ (fun k => ?_) i <;> simp only [out_left,out_right,history_val,pending_val] <;> omega

private theorem values_other {q m : ℕ} (t : ℕ) (h : t ≤ m) (x : Bits (width q m)) (i : Fin (width q m))
    (first : i ≠ start q m) (later : ∀ stage : Fin m, stage.val < t → ∀ j, i ≠ (transition q m stage).output j) :
    values q m t h x i = x i := by
  induction t with
  | zero => simp [values,Function.update_of_ne first]
  | succ t ih =>
    rw [values]
    dsimp only
    rw [V19ReversibleTransducerLogic.apply_other]
    · exact ih (by omega) (fun stage seen => later stage (by omega))
    · exact later ⟨t,by omega⟩ (Nat.lt_succ_self t)

private theorem values_data {q m : ℕ} (t : ℕ) (h : t ≤ m) (x : Bits (width q m)) (i : Fin (width q m))
    (low : i.val < payloadWidth q m) : values q m t h x i = x i := by
  apply values_other t h x i
  · apply disjoint
    simp only [start,history_val]
    omega
  · intro stage _ j
    exact disjoint (Nat.ne_of_lt (low.trans_le (stage_width stage j)))

private theorem values_blankHistory {q m : ℕ} (t : ℕ) (h : t < m)
    (d : Bits q) (b f : Bits m) (i : Fin 16) :
    values q m t h.le (registers d b f) (history q m (⟨t, h⟩ : Fin m).succ i) = false := by
  let a := history q m (⟨t,h⟩ : Fin m).succ i
  change values q m t h.le (registers d b f) a = false
  rw [values_other]
  · apply get_blank
    simp [a]
    omega
  · apply disjoint
    simp only [a,start,history_val,Fin.val_succ,Fin.val_zero,V19OpcodeBoundariesTable.encode]
    omega
  · intro stage seen j
    refine Fin.lastCases ?_ (fun k => ?_) j
    all_goals
      apply disjoint
      simp only [a,out_left,out_right,history_val,pending_val,Fin.val_succ]
      have hi := i.isLt
      try have hk := k.isLt
      omega

private theorem values_pending_before {q m : ℕ} (t : ℕ) (h : t ≤ m)
    (d : Bits q) (b f : Bits m) (i : Fin m) (future : t ≤ i.val) :
    values q m t h (registers d b f) (pending q m i) = false := by
  rw [values_other]
  · apply get_blank
    simp
    omega
  · apply disjoint
    simp only [start,history_val,pending_val,Fin.val_zero,V19OpcodeBoundariesTable.encode]
    omega
  · intro stage seen j
    refine Fin.lastCases ?_ (fun k => ?_) j
    all_goals
      apply disjoint
      simp only [out_left,out_right,history_val,pending_val,Fin.val_succ]
      have hi := stage.isLt
      try have hk := k.isLt
      omega

private def cursor {m : ℕ} (b : Bits m) (t : ℕ) : State :=
  ((List.ofFn b).take t).foldl V19OpcodeBoundaries.step .marker

private theorem cursor_succ {m : ℕ} (b : Bits m) (t : Fin m) :
    cursor b (t.val+1) = V19OpcodeBoundaries.step (cursor b t.val) (b t) := by
  unfold cursor
  rw [List.take_succ_eq_append_getElem (by simp),List.foldl_append]
  simp

private theorem scanned_value (start : State) (data : List Bool) (i : ℕ) (hi : i < data.length) :
    (V19OpcodeBoundaries.scan start data).1[i]'(by simpa using hi) =
      V19OpcodeBoundaries.emit ((data.take i).foldl V19OpcodeBoundaries.step start) data[i] := by
  induction data generalizing start i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero => rfl
    | succ i => simpa only [V19OpcodeBoundaries.scan,List.getElem_cons_succ,List.take_succ_cons,List.foldl_cons]
        using ih (V19OpcodeBoundaries.step start b) i (by simpa using hi)

def markerBits {m : ℕ} (b : Bits m) : Bits m :=
  fun i => ((V19OpcodeBoundaries.flags (List.ofFn b))[i.val]?).getD false

theorem markerBits_eq {m : ℕ} (b : Bits m) (i : Fin m) :
    markerBits b i = (V19OpcodeBoundaries.emit (cursor b i.val) (b i)).1 := by
  unfold markerBits V19OpcodeBoundaries.flags
  rw [List.getElem?_eq_getElem (by simp),Option.getD_some,List.getElem_map]
  rw [scanned_value .marker (List.ofFn b) i.val (by simp)]
  simp only [cursor,List.getElem_ofFn,Fin.eta]

private theorem values_state {q m : ℕ} (t : ℕ) (h : t ≤ m) (d : Bits q) (b f : Bits m) (i : Fin 16) :
    values q m t h (registers d b f) (history q m ⟨t,by omega⟩ i) =
      V19OpcodeBoundariesTable.oneHot (cursor b t) i := by
  induction t generalizing i with
  | zero =>
    change Function.update (registers d b f) (start q m) (!(registers d b f (start q m)))
      (history q m 0 i) = decide (i = V19OpcodeBoundariesTable.encode .marker)
    by_cases same : i = V19OpcodeBoundariesTable.encode .marker
    · subst i
      change Function.update (registers d b f) (start q m) (!(registers d b f (start q m)))
        (start q m) = _
      rw [Function.update_self,get_blank d b f _ (by simp [start])]
      simp
    · have ne : history q m 0 i ≠ history q m 0 (V19OpcodeBoundariesTable.encode .marker) :=
        fun eq => same (history_injective q m 0 eq)
      change history q m 0 i ≠ start q m at ne
      rw [Function.update_of_ne ne,get_blank d b f _ (by simp),decide_eq_false same]
  | succ t ih =>
    let u : Fin m := ⟨t,by omega⟩
    let L := transition q m u
    let prior := values q m t (by omega) (registers d b f)
    change V19ReversibleTransducerLogic.apply L V19OpcodeBoundariesTable.tests prior (history q m u.succ i) = _
    rw [← show L.output i.castSucc = history q m u.succ i from out_left q m u i]
    rw [V19ReversibleTransducerLogic.apply_output]
    have blank : prior (L.output i.castSucc) = false := by
      simpa only [L,out_left,prior] using values_blankHistory t u.isLt d b f i
    have slot : u.castSucc = (⟨t,by omega⟩ : Fin (m+1)) := Fin.ext rfl
    have reads : V19ReversibleTransducerLogic.read L prior = V19OpcodeBoundariesTable.input (cursor b t) (b u) := by
      funext j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp only [V19ReversibleTransducerLogic.read,L,in_right,V19OpcodeBoundariesTable.input_right,prior]
        rw [values_data t (by omega) _ _ (by simp only [byte_val,payloadWidth]; have := u.isLt; omega),get_byte]
      · simpa only [V19ReversibleTransducerLogic.read,L,in_left,V19OpcodeBoundariesTable.input_left,prior,slot]
          using ih (by omega) k
    rw [blank,reads,V19OpcodeBoundariesTable.truth,Bool.false_xor]
    rw [show cursor b (t+1) = V19OpcodeBoundaries.step (cursor b t) (b u) from cursor_succ b u]
    exact V19OpcodeBoundariesTable.input_left _ _ _

private theorem values_pending {q m : ℕ} (t : ℕ) (h : t ≤ m) (d : Bits q) (b f : Bits m)
    (i : Fin m) (past : i.val < t) : values q m t h (registers d b f) (pending q m i) = markerBits b i := by
  induction t with
  | zero => omega
  | succ t ih =>
    let u : Fin m := ⟨t,by omega⟩
    let L := transition q m u
    let prior := values q m t (by omega) (registers d b f)
    change V19ReversibleTransducerLogic.apply L V19OpcodeBoundariesTable.tests prior (pending q m i) = _
    by_cases here : i.val = t
    · have atStage : i = u := Fin.ext here
      rw [atStage,← show L.output (Fin.last 16) = pending q m u from out_right q m u]
      rw [V19ReversibleTransducerLogic.apply_output]
      have blank : prior (L.output (Fin.last 16)) = false := values_pending_before t (by omega) d b f u le_rfl
      have slot : u.castSucc = (⟨t,by omega⟩ : Fin (m+1)) := Fin.ext rfl
      have reads : V19ReversibleTransducerLogic.read L prior = V19OpcodeBoundariesTable.input (cursor b t) (b u) := by
        funext j
        refine Fin.lastCases ?_ (fun k => ?_) j
        · simp only [V19ReversibleTransducerLogic.read,L,in_right,V19OpcodeBoundariesTable.input_right,prior]
          rw [values_data t (by omega) _ _ (by simp only [byte_val,payloadWidth]; have := u.isLt; omega),get_byte]
        · simpa only [V19ReversibleTransducerLogic.read,L,in_left,V19OpcodeBoundariesTable.input_left,prior,slot] using
            values_state t (by omega) d b f k
      rw [blank,reads,V19OpcodeBoundariesTable.truth,Bool.false_xor,markerBits_eq]
      exact V19OpcodeBoundariesTable.input_right _ _
    · rw [V19ReversibleTransducerLogic.apply_other]
      · apply ih (by omega)
        omega
      · intro j
        refine Fin.lastCases ?_ (fun k => ?_) j
        · exact fun eq => here (congrArg Fin.val (pending_injective q m eq))
        · apply disjoint
          simp only [L,out_left,pending_val,history_val,Fin.val_succ]
          have hk := k.isLt
          have hu := u.isLt
          omega

private def Outside {q m : ℕ} (a : Fin (width q m)) : Prop := ∀ j, a ≠ flag q m j

private def Same {q m : ℕ} (x y : Bits (width q m)) : Prop := ∀ a, Outside a → x a = y a

private theorem regs_same {q m : ℕ} (d : Bits q) (b f g : Bits m) :
    Same (registers d b f) (registers d b g) := by
  intro a
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · intro; simp only [registers,Fin.append_left]
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · intro; simp only [registers,Fin.append_left,Fin.append_right]
      · intro outside; exact (outside k rfl).elim
  · intro; simp only [registers,Fin.append_right]

private theorem input_not_flag {q m : ℕ} (t : Fin m) (j : Fin 17) : Outside ((transition q m t).input j) := by
  intro k
  refine Fin.lastCases ?_ (fun i => ?_) j <;> apply disjoint <;>
    simp only [in_left,in_right,byte_val,flag_val,history_val,payloadWidth] <;> have := t.isLt <;> have := k.isLt <;> omega

private theorem values_same {q m : ℕ} (t : ℕ) (h : t ≤ m) {x y : Bits (width q m)} (agree : Same x y) :
    Same (values q m t h x) (values q m t h y) := by
  induction t with
  | zero =>
    intro a outside
    by_cases atStart : a = start q m
    · subst a
      simp only [values,Function.update_self]
      rw [agree _ (fun j => disjoint (by simp only [start,history_val,flag_val,payloadWidth]; have := j.isLt; omega))]
    · simpa only [values,Function.update_of_ne atStart] using agree a outside
  | succ t ih =>
    have prior := ih (by omega)
    let stage : Fin m := ⟨t,by omega⟩
    let L := transition q m stage
    intro a outside
    change V19ReversibleTransducerLogic.apply L V19OpcodeBoundariesTable.tests (values q m t (by omega) x) a =
      V19ReversibleTransducerLogic.apply L V19OpcodeBoundariesTable.tests (values q m t (by omega) y) a
    by_cases atOutput : ∃ j, a = L.output j
    · obtain ⟨j,rfl⟩ := atOutput
      rw [V19ReversibleTransducerLogic.apply_output,V19ReversibleTransducerLogic.apply_output,prior _ outside]
      have reads : V19ReversibleTransducerLogic.read L (values q m t (by omega) x) =
          V19ReversibleTransducerLogic.read L (values q m t (by omega) y) :=
        funext fun i => prior _ (input_not_flag stage i)
      rw [reads]
    · rw [V19ReversibleTransducerLogic.apply_other _ _ _ _ (fun j e => atOutput ⟨j,e⟩),
          V19ReversibleTransducerLogic.apply_other _ _ _ _ (fun j e => atOutput ⟨j,e⟩)]
      exact prior a outside

private theorem copy_value {m : ℕ} (j : Fin m) (bits : Bits m) :
    V19ReversibleTransducerLogic.eval (copyTests j) bits = bits j := by
  cases v : bits j <;> simp [copyTests,V19ReversibleTransducerLogic.eval,Test.eval,v]

private theorem copy_before_reverse {q m : ℕ} (d : Bits q) (b f : Bits m) :
    V19ReversibleTransducerLogic.apply (copyLayout q m) copyTests (values q m m le_rfl (registers d b f)) =
      values q m m le_rfl (registers d b (fun i => xor (f i) (markerBits b i))) := by
  funext a
  by_cases atFlag : ∃ j, a = flag q m j
  · obtain ⟨j,rfl⟩ := atFlag
    change V19ReversibleTransducerLogic.apply (copyLayout q m) copyTests
      (values q m m le_rfl (registers d b f)) ((copyLayout q m).output j) = _
    rw [V19ReversibleTransducerLogic.apply_output,copy_value]
    change xor (values q m m le_rfl (registers d b f) (flag q m j))
        (values q m m le_rfl (registers d b f) (pending q m j)) = _
    have lower : (flag q m j).val < payloadWidth q m := by simp only [flag_val,payloadWidth]; have := j.isLt; omega
    rw [values_data _ _ _ _ lower,get_flag,values_pending _ _ d b f j j.isLt,values_data _ _ _ _ lower,get_flag]
  · rw [V19ReversibleTransducerLogic.apply_other]
    · exact values_same _ _ (regs_same d b f _) a (fun j e => atFlag ⟨j,e⟩)
    · exact fun j e => atFlag ⟨j,e⟩

/-- The physical word preserves the arbitrary data and saved bytes, XORs
their boundary flags into the target, and restores the initially zero work. -/
theorem entry {q m : ℕ} (d : Bits q) (b f : Bits m) (a : Bits (width q m)) :
    run (word q m) (basis _ a) (basis _ (registers d b f)) =
      if a = registers d b (fun i => xor (f i) (markerBits b i)) then 1 else 0 :=
  V19ReversibleTransducerUncompute.uncompute_entry (body_entry q m m le_rfl)
    (V19ReversibleTransducerLogic.entry (copyLayout q m) copyTests) _ _ (copy_before_reverse d b f) a

theorem coherent {q m : ℕ} {S : Type*} [Fintype S] (d : S → Bits q) (b f : S → Bits m)
    (amplitude : S → ℂ) (a : Bits (width q m)) :
    (∑ i, run (word q m) (basis _ a) (basis _ (registers (d i) (b i) (f i))) * amplitude i) =
      ∑ i, if a = registers (d i) (b i) (fun j => xor (f i j) (markerBits (b i) j)) then amplitude i else 0 := by
  apply Finset.sum_congr rfl
  intro i _
  rw [entry]
  split <;> simp

end
end OwfCommit.V19OpcodeBoundariesPhysical
