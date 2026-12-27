import OwfCommit.Extraction.CHV.PivotOutcomeDigits
import OwfCommit.Extraction.CHV.PivotControllerRoute

/-! Emit the native observer's binary outcome field from the original
environment wires. The controller selects the first nonzero digit. -/
namespace OwfCommit.CHVPivotOutcome

open ClassicalInteraction NPRowCodec CHVPivotOutcomeDigits SimulatorCost FiniteGateSet
open ReversibleTransducerLogic ReversibleTransducerIO
open ReversibleTransducerStep (readCell)
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open private OwfCommit.CHVPivotControllerRoute.eval_flatMap_single
  OwfCommit.CHVPivotControllerRoute.readCell_append_left
  OwfCommit.CHVPivotControllerRoute.readCell_append_right
  OwfCommit.CHVPivotControllerRoute.readCell_take from OwfCommit.Extraction.CHV.PivotControllerRoute
open private OwfCommit.ReversibleTransducerIO.inputCoord from OwfCommit.Machines.ReversibleTransducerIO
open private OwfCommit.ReversibleOWFReadout.readCell_valid from OwfCommit.OneWayness.ReversibleOWFReadout

private def leading (e : ℕ) (z : Fin (e+1)) : List (Fin e × Bool) :=
  (List.finRange z.val).map (fun i => (Fin.castLE (Nat.le_of_lt_succ z.isLt) i,false))

private theorem leading_mem (e : ℕ) (z : Fin (e+1)) (i : Fin e) :
    (i,false) ∈ leading e z ↔ i.val < z.val := by
  constructor
  · intro h
    obtain ⟨g,_,h⟩ := List.mem_map.mp h
    have eq := congrArg (fun p : Fin e × Bool => p.1.val) h
    exact eq ▸ g.isLt
  · intro h
    exact List.mem_map.mpr ⟨⟨i.val,h⟩,List.mem_finRange _,by simp⟩

private theorem leading_nodup (e : ℕ) (z : Fin (e+1)) : ((leading e z).map Prod.fst).Nodup := by
  unfold leading
  rw [List.map_map]
  exact (List.nodup_finRange _).map (fun _ _ h => by
    have eq := congrArg (fun i : Fin e => i.val) h
    exact Fin.ext eq)

/-- The selected digit width is determined by the first one, including
the all-zero environment whose selected width is zero. -/
def leadingTest (e : ℕ) (z : Fin (e+1)) : Test e where
  literals := leading e z ++ if h : z.val < e then [(⟨z.val,h⟩,true)] else []
  nodup := by
    by_cases h : z.val < e
    · rw [dite_eq_left h,List.map_append,List.nodup_append]
      refine ⟨leading_nodup e z,by simp,?_⟩
      intro u mem v hit sameUV
      have sameV : v = (⟨z.val,h⟩ : Fin e) := by simpa using hit
      obtain ⟨⟨i,b⟩,hi,same⟩ := List.mem_map.mp mem
      obtain ⟨j,_,eq⟩ := List.mem_map.mp hi
      have val := congrArg (fun p : Fin e => p.val)
        ((congrArg Prod.fst eq).trans (same.trans (sameUV.trans sameV)))
      exact (Nat.ne_of_lt j.isLt) val
    · simpa only [dite_eq_right h,List.append_nil] using leading_nodup e z

private theorem leading_spec (e : ℕ) (z : Fin (e+1)) (x : Bits e) :
    (leadingTest e z).eval x = true ↔
      (∀ (i : Fin e), i.val < z.val → x i = false) ∧
      (∀ h : z.val < e, x ⟨z.val,h⟩ = true) := by
  have all : (leading e z).all (fun p => x p.1 == p.2) = true ↔
      ∀ (i : Fin e), i.val < z.val → x i = false := by
    rw [List.all_eq_true]
    constructor
    · intro h i hi
      exact of_decide_eq_true (h (i,false) ((leading_mem e z i).mpr hi))
    · rintro h ⟨i,b⟩ mem
      obtain ⟨g,_,eq⟩ := List.mem_map.mp mem
      have hb : b = false := (congrArg Prod.snd eq).symm
      subst b
      exact decide_eq_true (h i ((leading_mem e z i).mp mem))
  simp only [leadingTest,Test.eval,List.all_append,Bool.and_eq_true,all]
  by_cases h : z.val < e
  · simp [h]
  · simp [h]

private theorem leading_unique (e : ℕ) (a b : Fin (e+1)) (x : Bits e)
    (ha : (leadingTest e a).eval x = true) (hb : (leadingTest e b).eval x = true) : a = b := by
  obtain ⟨zerosA,topA⟩ := (leading_spec e a x).mp ha
  obtain ⟨zerosB,topB⟩ := (leading_spec e b x).mp hb
  apply Fin.ext
  rcases lt_trichotomy a.val b.val with lt | eq | gt
  · have fit : a.val < e := lt.trans_le (Nat.le_of_lt_succ b.isLt)
    exact (Bool.false_ne_true ((zerosB ⟨a.val,fit⟩ lt).symm.trans (topA fit))).elim
  · exact eq
  · have fit : b.val < e := gt.trans_le (Nat.le_of_lt_succ a.isLt)
    exact (Bool.false_ne_true ((zerosA ⟨b.val,fit⟩ gt).symm.trans (topB fit))).elim

def zeros (e : ℕ) (a : Fin (2^e)) : Fin (e+1) :=
  ⟨e-digitWidth a.val,Nat.lt_succ_of_le (Nat.sub_le _ _)⟩

theorem actual_width (e : ℕ) (a : Fin (2^e)) :
    e-(zeros e a).val = digitWidth a.val := by
  change e-(e-digitWidth a.val) = digitWidth a.val
  have := width_le e a
  omega

private theorem envBit_prefix (e : ℕ) (a : Fin (2^e)) (i : Fin e) (hi : i.val < (zeros e a).val) :
    (basis e).symm a i = false := by
  have h := congrArg (fun s : Message => s[i.val]?) (environment_digits e a)
  have fit : i.val < (List.replicate (e-digitWidth a.val) false).length := by simpa [zeros] using hi
  have fit' : i.val < e-digitWidth a.val := hi
  rw [List.getElem?_append_left fit] at h
  simpa [fit'] using h

private theorem envBit_payload (e : ℕ) (a : Fin (2^e)) (i : ℕ) (hi : i < digitWidth a.val) :
    readCell (digits a.val) i true =
      (basis e).symm a ⟨(zeros e a).val+i,by have bound := width_le e a; dsimp [zeros]; omega⟩ := by
  let ix := (zeros e a).val+i
  have fit : ix < e := by
    have bound := width_le e a
    dsimp [ix,zeros]
    omega
  have prefixFit : (List.replicate (e-digitWidth a.val) false).length ≤ ix := by simp [ix,zeros]
  have h := congrArg (fun s : Message => s[ix]?) (environment_digits e a)
  rw [List.getElem?_append_right prefixFit] at h
  have shift : ix-(List.replicate (e-digitWidth a.val) false).length = i := by simp [ix,zeros]
  rw [shift] at h
  simp only [List.getElem?_ofFn,fit] at h
  change readCell (digits a.val) i true = (basis e).symm a ⟨ix,fit⟩
  simp [readCell,← h]

theorem actual_leading (e : ℕ) (a : Fin (2^e)) :
    (leadingTest e (zeros e a)).eval ((basis e).symm a) = true := by
  rw [leading_spec]
  refine ⟨envBit_prefix e a,?_⟩
  intro fit
  have pos : 0 < digitWidth a.val := by
    dsimp [zeros] at fit
    omega
  have top := digits_first a.val pos.ne'
  have bit := envBit_payload e a 0 pos
  have isTrue : readCell (digits a.val) 0 true = true := by
    cases h : digits a.val with
    | nil => simp [h] at top
    | cons b l => simpa [h,readCell] using top
  exact bit.symm.trans isTrue

theorem other_leading (e : ℕ) (a : Fin (2^e)) (z : Fin (e+1)) (different : z ≠ zeros e a) :
    (leadingTest e z).eval ((basis e).symm a) = false := by
  by_contra! ok
  have yes : (leadingTest e z).eval ((basis e).symm a) = true := by
    cases h : (leadingTest e z).eval ((basis e).symm a) <;> simp_all
  exact different (leading_unique e z (zeros e a) _ yes (actual_leading e a))

private theorem leading_max (e : ℕ) (z : Fin (e+1)) {i : Fin e} {b : Bool}
    (mem : (i,b) ∈ (leadingTest e z).literals) : i.val ≤ z.val := by
  change (i,b) ∈ leading e z ++ (if h : z.val < e then [(⟨z.val,h⟩,true)] else []) at mem
  rcases List.mem_append.mp mem with base | base
  · obtain ⟨j,_,eq⟩ := List.mem_map.mp base
    have value := congrArg (fun p : Fin e × Bool => p.1.val) eq
    exact value ▸ (Nat.le_of_lt j.isLt)
  · split at base
    · have eq := List.mem_singleton.mp base
      exact (congrArg (fun p : Fin e × Bool => p.1.val) eq).le
    · cases base

private def payloadTest (e : ℕ) (z : Fin (e+1)) (i : Fin e) (after : z.val < i.val) : Test e where
  literals := (leadingTest e z).literals ++ [(i,true)]
  nodup := by
    rw [List.map_append,List.nodup_append]
    refine ⟨(leadingTest e z).nodup,by simp,?_⟩
    intro u mem v hit sameUV
    have sameV : v = i := by simpa using hit
    obtain ⟨⟨j,b⟩,old,same⟩ := List.mem_map.mp mem
    exact (Nat.not_le_of_lt after) ((same.trans (sameUV.trans sameV)) ▸ leading_max e z old)

private theorem payloadTest_eval (e : ℕ) (z : Fin (e+1)) (i : Fin e) (after : z.val < i.val) (x : Bits e) :
    (payloadTest e z i after).eval x = ((leadingTest e z).eval x && x i) := by
  simp [payloadTest,Test.eval,List.all_append]

private def atLead (e : ℕ) (z : Fin (e+1)) (i : ℕ) (data : Bool) : List (Test e) :=
  let len := e-z.val
  if data then
    if i < len then [leadingTest e z]
    else if inside : len < i ∧ i ≤ 2*len then
      if front : i = len+1 then [leadingTest e z]
      else [payloadTest e z ⟨z.val+(i-len-1),by omega⟩
        (by change z.val < z.val+(i-len-1); omega)]
    else []
  else if i ≤ 2*len then [leadingTest e z] else []

private theorem atLead_other (e : ℕ) (a : Fin (2^e)) (z : Fin (e+1)) (i : ℕ) (data : Bool)
    (different : z ≠ zeros e a) : eval (atLead e z i data) ((basis e).symm a) = false := by
  have no := other_leading e a z different
  unfold atLead
  dsimp only
  split
  · split
    · simp [eval,no]
    · split
      · split <;> simp [eval,no,payloadTest_eval]
      · rfl
  · split <;> simp [eval,no]

private theorem atLead_actual (e : ℕ) (a : Fin (2^e)) (i : ℕ) (data : Bool) :
    eval (atLead e (zeros e a) i data) ((basis e).symm a) = readCell (encodeNat a.val) i data := by
  have live := actual_leading e a
  unfold atLead
  dsimp only
  simp only [actual_width]
  cases data
  · rw [OwfCommit.ReversibleOWFReadout.readCell_valid,encodeNat_length]
    simp only [Bool.false_eq_true,ite_false]
    change eval (if i ≤ 2*digitWidth a.val then _ else _) _ = _
    by_cases inside : i ≤ 2*digitWidth a.val
    · have fit : i < 2*digitWidth a.val+1 := by omega
      simp [eval,inside,live,show i < 2*Nat.clog 2 (a.val+1)+1 from fit]
    · have fit : ¬ i < 2*digitWidth a.val+1 := by omega
      simp [eval,inside,show ¬ i < 2*Nat.clog 2 (a.val+1)+1 from fit]
  · simp only [ite_true]
    rw [encodeNat_digits]
    by_cases early : i < digitWidth a.val
    · rw [ite_eq_left early,OwfCommit.CHVPivotControllerRoute.readCell_append_left _ _ _ _
        (by simpa using early)]
      simp [eval,live,readCell,early]
    · rw [ite_eq_right early,OwfCommit.CHVPivotControllerRoute.readCell_append_right _ _ _ _
        (by simpa using Nat.le_of_not_gt early),List.length_replicate]
      by_cases inside : digitWidth a.val < i ∧ i ≤ 2*digitWidth a.val
      · rw [dite_eq_left inside]
        have shift : i-digitWidth a.val = i-digitWidth a.val-1+1 := by omega
        conv_rhs => rw [shift]
        by_cases front : i = digitWidth a.val+1
        · rw [dite_eq_left front]
          have isZero : i-digitWidth a.val-1 = 0 := by omega
          have cap : (zeros e a).val < e := by
            have nw := actual_width e a
            omega
          have bit := envBit_payload e a 0 (by omega)
          have top := ((leading_spec e (zeros e a) ((basis e).symm a)).mp live).2 cap
          simp only [Nat.add_zero] at bit
          have suffix : readCell (digits a.val) 0 true = true := bit.trans top
          simp [eval,live,isZero,readCell] at suffix ⊢
          exact suffix
        · rw [dite_eq_right front]
          simp only [eval,Bool.xor_false,payloadTest_eval,live,Bool.true_and]
          change (basis e).symm a _ = readCell (digits a.val) (i-digitWidth a.val-1) true
          exact (envBit_payload e a _ (by omega)).symm
      · rw [dite_eq_right inside]
        by_cases boundary : i = digitWidth a.val
        · simp [boundary,eval,readCell]
        · have beyond : 2*digitWidth a.val < i := by omega
          have shift : i-digitWidth a.val = i-digitWidth a.val-1+1 := by omega
          rw [shift]
          have missing : (digits a.val)[i-digitWidth a.val-1]? = none := by
            apply List.getElem?_eq_none_iff.mpr
            rw [digits_length]
            omega
          simp [eval,readCell,missing]

/-- A finite encoder with one possible term per leading-zero count and
no case split over numeric outcome values. -/
def suffixClauses (e i : ℕ) (data : Bool) : List (Test e) :=
  (List.finRange (e+1)).flatMap fun z => atLead e z i data

theorem suffix_exact (e : ℕ) (a : Fin (2^e)) (i : ℕ) (data : Bool) :
    eval (suffixClauses e i data) ((basis e).symm a) = readCell (encodeNat a.val) i data := by
  rw [suffixClauses,OwfCommit.CHVPivotControllerRoute.eval_flatMap_single _
    (List.nodup_finRange _) _ (zeros e a) _
    (fun z no => atLead_other e a z i data no)]
  simp [atLead_actual]

theorem suffix_count (e i : ℕ) (data : Bool) : (suffixClauses e i data).length ≤ e+1 := by
  have one (z : Fin (e+1)) : (atLead e z i data).length ≤ 1 := by
    unfold atLead
    dsimp only
    split
    · split
      · simp
      · split
        · split <;> simp
        · simp
    · split <;> simp
  unfold suffixClauses
  let all := List.finRange (e+1)
  have total : (all.flatMap fun z => atLead e z i data).length ≤ all.length := by
    induction all with
    | nil => simp
    | cons z rest ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      exact (Nat.add_le_add (one z) ih).trans_eq (by omega)
  simpa [all] using total

private theorem leadingTest_arity (e : ℕ) (z : Fin (e+1)) :
    (leadingTest e z).literals.length ≤ e+1 := by
  unfold leadingTest
  simp only [List.length_append,leading,List.length_map,List.length_finRange]
  have fit : z.val ≤ e := Nat.le_of_lt_succ z.isLt
  split <;> simp [fit]

theorem suffix_arity (e i : ℕ) (data : Bool) (t : Test e) (mem : t ∈ suffixClauses e i data) :
    t.literals.length ≤ e+2 := by
  obtain ⟨z,_,hit⟩ := List.mem_flatMap.mp mem
  have lead := leadingTest_arity e z
  unfold atLead at hit
  dsimp only at hit
  split at hit
  · split at hit
    · obtain rfl := List.mem_singleton.mp hit
      omega
    · split at hit
      · split at hit
        · obtain rfl := List.mem_singleton.mp hit
          omega
        · obtain rfl := List.mem_singleton.mp hit
          simp [payloadTest]
          omega
      · cases hit
  · split at hit
    · obtain rfl := List.mem_singleton.mp hit
      omega
    · cases hit

/-- The observer's fixed guarded request bytes precede the actual
measured outcome field. The word can target precisely the input cells
within the observer clock. -/
def observerClauses (e w : ℕ) (headBytes : Message) (j : Fin (2*w)) : List (Test e) :=
  let coordinate := (OwfCommit.ReversibleTransducerIO.inputCoord w).symm j
  let i := coordinate.elim Fin.val Fin.val
  let data := coordinate.elim (fun _ => false) (fun _ => true)
  if i < headBytes.length then
    if readCell headBytes i data then [⟨[],by simp⟩] else []
  else suffixClauses e (i-headBytes.length) data

private theorem observerCell (e : ℕ) (a : Fin (2^e)) (headBytes : Message) (i : ℕ) (data : Bool) :
    eval (if i < headBytes.length then
      if readCell headBytes i data then [⟨[],by simp⟩] else []
      else suffixClauses e (i-headBytes.length) data) ((basis e).symm a) =
        readCell (headBytes ++ encodeNat a.val) i data := by
  by_cases inside : i < headBytes.length
  · rw [ite_eq_left inside,OwfCommit.CHVPivotControllerRoute.readCell_append_left _ _ _ _ inside]
    cases readCell headBytes i data <;> simp [eval,Test.eval]
  · rw [ite_eq_right inside,OwfCommit.CHVPivotControllerRoute.readCell_append_right _ _ _ _
      (Nat.le_of_not_gt inside),suffix_exact]

theorem observerClauses_exact (e w : ℕ) (a : Fin (2^e)) (headBytes : Message) (j : Fin (2*w)) :
    eval (observerClauses e w headBytes j) ((basis e).symm a) =
      inputCode w ((headBytes ++ encodeNat a.val).take w) j := by
  unfold observerClauses inputCode
  rcases (OwfCommit.ReversibleTransducerIO.inputCoord w).symm j with i | i
  · exact (observerCell e a headBytes i.val false).trans
      (OwfCommit.CHVPivotControllerRoute.readCell_take _ w i false).symm
  · exact (observerCell e a headBytes i.val true).trans
      (OwfCommit.CHVPivotControllerRoute.readCell_take _ w i true).symm

theorem observerClauses_count (e w : ℕ) (headBytes : Message) (j : Fin (2*w)) :
    (observerClauses e w headBytes j).length ≤ e+1 := by
  unfold observerClauses
  dsimp only
  split
  · split <;> simp
  · apply suffix_count

theorem observerClauses_arity (e w : ℕ) (headBytes : Message) (j : Fin (2*w)) (t : Test e)
    (mem : t ∈ observerClauses e w headBytes j) : t.literals.length ≤ e+2 := by
  unfold observerClauses at mem
  dsimp only at mem
  split at mem
  · split at mem
    · obtain rfl := List.mem_singleton.mp mem
      simp
    · cases mem
  · exact suffix_arity _ _ _ t mem

/-- The layout addresses only genuine environment wires. Surrounding
padding and the retained reference have no effect on the encoded field. -/
def observerWord {q e w : ℕ} (L : Layout q e (2*w)) (headBytes : Message) :=
  word L (observerClauses e w headBytes)

theorem observerWord_length {q e w : ℕ} (L : Layout q e (2*w)) (headBytes : Message) :
    (observerWord L headBytes).length ≤ (2*(e+2)+(e+3)^3)*(2*w*(e+1)) := by
  have budget := word_length L (observerClauses e w headBytes) (e+2)
    (fun j => observerClauses_arity e w headBytes j)
  refine budget.trans (Nat.mul_le_mul_left _ ?_)
  calc
    _ ≤ ∑ _ : Fin (2*w), (e+1) := Finset.sum_le_sum fun j _ => observerClauses_count e w headBytes j
    _ = _ := by simp

theorem observerWord_output {q e w : ℕ} (L : Layout q e (2*w)) (headBytes : Message)
    (a : Fin (2^e)) (x : Bits q) (basisValue : read L x = (basis e).symm a) (j : Fin (2*w)) :
    apply L (observerClauses e w headBytes) x (L.output j) =
      xor (x (L.output j)) (inputCode w ((headBytes ++ encodeNat a.val).take w) j) := by
  rw [apply_output,basisValue,observerClauses_exact]

open scoped Classical in
theorem observerWord_entry {q e w : ℕ} (L : Layout q e (2*w)) (headBytes : Message) (x y : Bits q) :
    run (observerWord L headBytes) (basis q y) (basis q x) =
      if y = apply L (observerClauses e w headBytes) x then 1 else 0 :=
  entry L _ y x

end OwfCommit.CHVPivotOutcome
