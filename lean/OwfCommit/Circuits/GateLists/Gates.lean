import OwfCommit.Circuits.Gates.FiniteGateSet

/-!
# Fixed wiring with classical enables

For given width and number of sweeps the ordered list of gate locations
is independent of the classical input. A sweep is sequential. Each of its
locations has its own classical bit, so several locations may be active.
Semantics is the product of the enabled local matrices in causal order.
The conversion to addressed programs and the padded converse are exact.
-/
namespace OwfCommit.CircuitGates

open Matrix FiniteGateSet SimulatorCost

variable {q : ℕ}

/-- Both directions of each local gate have separate places in a sweep. -/
abbrev Location (q : ℕ) := Local q × Bool

inductive Opcode where
  | h | t | x | cnot | toffoli
  deriving DecidableEq

/-- A fixed rectangular enumeration. Unused addresses repeat the last
used one. This uniquely specifies each gate with fewer than three inputs. -/
abbrev Slot (q : ℕ) := Opcode × Fin q × Fin q × Fin q × Bool

def slot : Location q → Slot q
  | (.h i,b) => (.h,i,i,i,b)
  | (.t i,b) => (.t,i,i,i,b)
  | (.x i,b) => (.x,i,i,i,b)
  | (.cnot i j _,b) => (.cnot,i,j,j,b)
  | (.toffoli i j k _ _ _,b) => (.toffoli,i,j,k,b)

def location : Slot q → Option (Location q)
  | (.h,i,j,k,b) => if i = j ∧ i = k then some (.h i,b) else none
  | (.t,i,j,k,b) => if i = j ∧ i = k then some (.t i,b) else none
  | (.x,i,j,k,b) => if i = j ∧ i = k then some (.x i,b) else none
  | (.cnot,i,j,k,b) =>
    if h : i ≠ j ∧ j = k then some (.cnot i j h.1,b) else none
  | (.toffoli,i,j,k,b) =>
    if h : i ≠ j ∧ i ≠ k ∧ j ≠ k then some (.toffoli i j k h.1 h.2.1 h.2.2,b) else none

@[simp] theorem location_slot (a : Location q) : location (slot a) = some a := by
  rcases a with ⟨g,b⟩
  cases g <;> simp_all [location,slot]

theorem slot_of_location {a : Location q} {s : Slot q} (h : location s = some a) :
    slot a = s := by
  rcases s with ⟨tag,i,j,k,b⟩
  cases tag <;> simp only [location] at h <;> split at h
  all_goals first | contradiction | cases h; simp_all [slot] <;> grind

theorem slot_injective : Function.Injective (slot (q := q)) := by
  intro x y same
  simpa using congrArg location same

def slots (q : ℕ) : List (Slot q) :=
  ([.h,.t,.x,.cnot,.toffoli] : List Opcode) ×ˢ
    (List.finRange q ×ˢ (List.finRange q ×ˢ (List.finRange q ×ˢ [false,true])))

theorem slots_nodup (q : ℕ) : (slots q).Nodup := by
  have h := List.nodup_finRange q
  exact List.Nodup.product (by decide) (h.product (h.product (h.product (by decide))))

theorem mem_slots (s : Slot q) : s ∈ slots q := by
  rcases s with ⟨tag,i,j,k,b⟩
  unfold slots
  simp only [List.mem_product,List.mem_finRange,true_and]
  cases tag <;> cases b <;> simp

theorem slots_length (q : ℕ) : (slots q).length = 10*q^3 := by
  simp only [slots,List.length_product,List.length_finRange,List.length_cons,List.length_nil]
  ring

/-- Every valid location occurs exactly once, in this fixed order. -/
def wiring (q : ℕ) : List (Location q) := (slots q).filterMap location

theorem wiring_nodup (q : ℕ) : (wiring q).Nodup :=
  (slots_nodup q).filterMap fun _ _ _ h k =>
    (slot_of_location h).symm.trans (slot_of_location k)

theorem mem_wiring (a : Location q) : a ∈ wiring q :=
  List.mem_filterMap.mpr ⟨slot a,mem_slots _,location_slot a⟩

theorem wiring_length (q : ℕ) : (wiring q).length ≤ 10*q^3 :=
  (List.length_filterMap_le ..).trans_eq (slots_length q)

abbrev Mask (q : ℕ) := Local q → Bool → Bool

structure Circuit (q : ℕ) where
  depth : ℕ
  enabled : Fin depth → Local q → Bool → Bool

/-- Count even the disabled locations. The actual serial depth is bounded
by this count. `depth` counts whole sweeps of the wiring. -/
def Circuit.size (C : Circuit q) : ℕ := C.depth * (wiring q).length

theorem Circuit.size_le (C : Circuit q) : C.size ≤ C.depth * (10 * (q+1)^3) :=
  Nat.mul_le_mul_left _ ((wiring_length q).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ q) 3)))

noncomputable section

def matrixAt (e : Mask q) (a : Location q) : Operator (2^q) :=
  if e a.1 a.2 then (if a.2 then a.1.denote.valᴴ else a.1.denote.val) else 1

def sweep (e : Mask q) : List (Location q) → Operator (2^q)
  | [] => 1
  | a::rest => sweep e rest * matrixAt e a

def product : List (Mask q) → Operator (2^q)
  | [] => 1
  | e::rest => product rest * sweep e (wiring q)

def Circuit.matrix (C : Circuit q) : Operator (2^q) := product (List.ofFn C.enabled)

end

/-! ## From a circuit to an addressed word -/

def emit (a : Location q) : Step gates (2^q) := stepOf a.1 a.2

def project (s : Step gates (2^q)) : Location q :=
  ((Nat.pow_right_injective Nat.one_lt_two s.1.dim : s.1.qubits = q) ▸ s.1.command,s.2)

@[simp] theorem emit_project (s : Step gates (2^q)) : emit (project s) = s := by
  obtain ⟨⟨w,h,g⟩,b⟩ := s
  obtain rfl : w = q := Nat.pow_right_injective Nat.one_lt_two h
  rfl

@[simp] theorem project_emit (a : Location q) : project (emit a) = a := rfl

def active (e : Mask q) (l : List (Location q)) : List (Step gates (2^q)) :=
  (l.filter (fun a => e a.1 a.2)).map emit

def lower (l : List (Mask q)) : List (Step gates (2^q)) :=
  l.flatMap (fun e => active e (wiring q))

def Circuit.word (C : Circuit q) : List (Step gates (2^q)) := lower (List.ofFn C.enabled)

theorem active_run (e : Mask q) (l : List (Location q)) : run (active e l) = sweep e l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    unfold active at *
    cases h : e a.1 a.2 <;>
      simp only [List.filter_cons,h,Bool.false_eq_true,ite_false,ite_true,List.map_cons,
        run,ih,sweep,matrixAt,Matrix.mul_one]
    rfl

theorem lower_run (l : List (Mask q)) : run (lower l) = product l := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    unfold lower at *
    rw [List.flatMap_cons,run_append,product,active_run,ih]

theorem Circuit.exact_run (C : Circuit q) : run C.word = C.matrix :=
  lower_run (List.ofFn C.enabled)

theorem Circuit.unitary (C : Circuit q) : C.matrix * C.matrixᴴ = 1 := by
  rw [← C.exact_run,run_unitary]

theorem Circuit.gram (C : Circuit q) : C.matrixᴴ * C.matrix = 1 :=
  Unitary.coe_star_mul_self
    (⟨C.matrix,Matrix.mem_unitaryGroup_iff.mpr C.unitary⟩ : unitaryGroup (Fin (2^q)) ℂ)

theorem lower_length (l : List (Mask q)) : (lower l).length ≤ l.length * (wiring q).length := by
  induction l with
  | nil => simp [lower]
  | cons e rest ih =>
    have step : (active e (wiring q)).length ≤ (wiring q).length := by
      rw [active,List.length_map]
      exact List.length_filter_le ..
    unfold lower at *
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih step

theorem Circuit.word_length_le (C : Circuit q) : C.word.length ≤ C.size := by
  simpa only [Circuit.word,Circuit.size,List.length_ofFn] using lower_length (List.ofFn C.enabled)

/-! ## From an addressed word to a circuit -/

def choose : Option (Step gates (2^q)) → Mask q
  | none => fun _ _ => false
  | some s => fun g b => decide (slot (g,b) = slot (project s))

/-- Each position is a separate sweep. A missing instruction selects no
location, giving identity padding to any public budget. -/
def place (t : ℕ) (L : List (Step gates (2^q))) : Circuit q :=
  ⟨t,fun i => choose L[i.val]?⟩

@[simp] theorem place_depth (t : ℕ) (L : List (Step gates (2^q))) : (place t L).depth = t := rfl

theorem place_active (t : ℕ) (L : List (Step gates (2^q))) (i : Fin t) (g : Local q) (b : Bool) :
    (place t L).enabled i g b = true ↔ L[i.val]? = some (stepOf g b) := by
  change choose L[i.val]? g b = true ↔ _
  cases L[i.val]? with
  | none => simp [choose]
  | some s =>
    simp only [choose,decide_eq_true_eq,slot_injective.eq_iff,Option.some.injEq]
    constructor
    · intro h
      rw [← emit_project s,← h]
      rfl
    · rintro rfl
      rfl

open scoped Classical in
private theorem pick (a : Location q) (l : List (Location q)) (h : l.Nodup) :
    active (choose (some (emit a))) l = if a ∈ l then [emit a] else [] := by
  induction l with
  | nil => simp [active]
  | cons b l ih =>
    have tail := ih (List.nodup_cons.mp h).2
    unfold active at *
    rw [List.filter_cons]
    by_cases same : b = a
    · subst b
      simp [choose,(List.nodup_cons.mp h).1] at tail ⊢
      exact tail
    · simp [choose,slot_injective.eq_iff,same,Ne.symm same] at tail ⊢
      exact tail

theorem choose_active (s : Option (Step gates (2^q))) : active (choose s) (wiring q) = s.toList := by
  cases s with
  | none => simp [active,choose]
  | some a => simpa [mem_wiring] using pick (project a) (wiring q) (wiring_nodup q)

theorem place_take (t : ℕ) (L : List (Step gates (2^q))) :
    (place t L).word = L.take t := by
  induction t generalizing L with
  | zero => simp [place,Circuit.word,lower]
  | succ t ih =>
    cases L with
    | nil =>
      have h := ih []
      simp only [place,Circuit.word,lower,List.getElem?_nil,List.take_nil] at h ⊢
      rw [List.ofFn_succ,List.flatMap_cons,choose_active,h]
      rfl
    | cons a l =>
      simp only [place,Circuit.word,lower,List.ofFn_succ,List.flatMap_cons,
        Fin.val_zero,Fin.val_succ,List.getElem?_cons_zero,List.getElem?_cons_succ,
        choose_active,List.take_succ_cons]
      exact congrArg (a :: ·) (ih l)

theorem place_word (t : ℕ) (L : List (Step gates (2^q))) (h : L.length ≤ t) :
    (place t L).word = L := by
  rw [place_take,List.take_of_length_le h]

theorem place_matrix (t : ℕ) (L : List (Step gates (2^q))) (h : L.length ≤ t) :
    (place t L).matrix = run L := by
  rw [← Circuit.exact_run,place_word t L h]

end OwfCommit.CircuitGates
