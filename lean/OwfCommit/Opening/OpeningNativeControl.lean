import OwfCommit.Opening.OpeningControlledGate
import OwfCommit.Opening.OpeningControlledGateHadamard

/-! Lower coherent control of an addressed answer word to the original finite
alphabet, with one appended enable wire and one appended clean scratch wire. -/
namespace OwfCommit.OpeningNativeControl

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open OpeningControlledGate SZKPhaseToggle
open private OwfCommit.GateStream.validate_word_raw from OwfCommit.Circuits.Gates.GateStream

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

abbrev dataWire {q : ℕ} (i : Fin q) : Fin (q+2) := Fin.castAdd 2 i
abbrev enableWire (q : ℕ) : Fin (q+2) := Fin.natAdd q (0 : Fin 2)
abbrev scratchWire (q : ℕ) : Fin (q+2) := Fin.natAdd q (1 : Fin 2)

@[simp] private theorem data_ne_enable {q : ℕ} (i : Fin q) : dataWire i ≠ enableWire q := by
  intro eq
  have h := congrArg Fin.val eq
  change i.val = q at h
  omega

@[simp] private theorem data_ne_scratch {q : ℕ} (i : Fin q) : dataWire i ≠ scratchWire q := by
  intro eq
  have h := congrArg Fin.val eq
  change i.val = q+1 at h
  omega

@[simp] private theorem enable_ne_scratch (q : ℕ) : enableWire q ≠ scratchWire q := by
  intro eq
  have h := congrArg Fin.val eq
  change q+0 = q+1 at h
  omega

@[simp] private theorem data_eq {q : ℕ} (i j : Fin q) : dataWire i = dataWire j ↔ i = j :=
  ⟨fun eq => Fin.ext (congrArg (fun k : Fin (q+2) => k.val) eq),congrArg dataWire⟩

def bits {q : ℕ} (enabled : Bool) (x : Bits q) : Bits (q+2) :=
  Fin.addCases x fun i : Fin 2 => if i = 0 then enabled else false

@[simp] theorem bits_data {q : ℕ} (enabled : Bool) (x : Bits q) (i : Fin q) :
    bits enabled x (dataWire i) = x i := Fin.addCases_left ..

@[simp] theorem bits_enable {q : ℕ} (enabled : Bool) (x : Bits q) :
    bits enabled x (enableWire q) = enabled := by simp [bits]

@[simp] theorem bits_scratch {q : ℕ} (enabled : Bool) (x : Bits q) :
    bits enabled x (scratchWire q) = false := by simp [bits]

private theorem bits_injective {q : ℕ} (enabled : Bool) :
    Function.Injective (bits (q := q) enabled) := by
  intro x y h
  funext i
  simpa using congrFun h (dataWire i)

private theorem bits_characterize {q : ℕ} (enabled : Bool) (a : Bits (q+2)) :
    (∃ x, a = bits enabled x) ↔ a (enableWire q) = enabled ∧ a (scratchWire q) = false := by
  constructor
  · rintro ⟨x,rfl⟩
    simp
  · rintro ⟨active,clean⟩
    refine ⟨fun i => a (dataWire i),?_⟩
    funext i
    refine Fin.addCases (fun j => ?_) (fun j : Fin 2 => ?_) i
    · simp
    · fin_cases j
      · change a (enableWire q) = bits enabled _ (enableWire q)
        simpa only [bits_enable] using active
      · change a (scratchWire q) = bits enabled _ (scratchWire q)
        simpa only [bits_scratch] using clean

private theorem bits_update {q : ℕ} (enabled : Bool) (x : Bits q) (t : Fin q) (b : Bool) :
    Function.update (bits enabled x) (dataWire t) b = bits enabled (Function.update x t b) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j : Fin 2 => ?_) i
  · by_cases same : j = t
    · subst j
      simp
    · rw [Function.update_of_ne ((data_eq j t).not.mpr same),bits_data,bits_data,Function.update_of_ne same]
  · fin_cases j
    · change Function.update (bits enabled x) (dataWire t) b (enableWire q) =
        bits enabled (Function.update x t b) (enableWire q)
      rw [Function.update_of_ne (data_ne_enable t).symm,bits_enable,bits_enable]
    · change Function.update (bits enabled x) (dataWire t) b (scratchWire q) =
        bits enabled (Function.update x t b) (scratchWire q)
      rw [Function.update_of_ne (data_ne_scratch t).symm,bits_scratch,bits_scratch]

/-- Embed all source basis columns in a fixed enable sector with clean scratch. -/
def encoding {q : ℕ} (enabled : Bool) : Fin (2^q) ↪ Fin (2^(q+2)) :=
  (basis q).symm.toEmbedding.trans
    ((⟨bits enabled,bits_injective enabled⟩ : Bits q ↪ Bits (q+2)).trans (basis (q+2)).toEmbedding)

@[simp] theorem encoding_at {q : ℕ} (enabled : Bool) (x : Bits q) :
    encoding enabled (basis q x) = basis (q+2) (bits enabled x) := by simp [encoding]

private theorem compileDistinct {q : ℕ} (controls : List (Fin q)) (target : Fin q)
    (distinct : (target::controls).Nodup) :
    (dataWire target :: scratchWire q :: enableWire q :: controls.map dataWire).Nodup := by
  have mapped := distinct.map (fun a b h => (data_eq a b).mp h)
  have out := List.nodup_cons.mp mapped
  have hs : scratchWire q ∉ controls.map dataWire := by simp [List.mem_map]
  have he : enableWire q ∉ controls.map dataWire := by simp [List.mem_map]
  exact .cons (by simp [out.1])
    (.cons (by simp [hs,(enable_ne_scratch q).symm]) (.cons he out.2))

private def toggleWord {q : ℕ} (controls : List (Fin q)) (target : Fin q)
    (distinct : (target::controls).Nodup) : Word (q+2) :=
  controlledToggle (enableWire q) (controls.map dataWire) (dataWire target) (scratchWire q)
    (compileDistinct controls target distinct)

private def gateWord {q : ℕ} (op : Local q) (inverse : Bool) : Word (q+2) :=
  match op with
  | .h i => OpeningControlledGateHadamard.word (enableWire q) (dataWire i) (data_ne_enable i).symm
  | .t i => controlledT (enableWire q) (dataWire i) (scratchWire q) (data_ne_enable i).symm
      (enable_ne_scratch q) (data_ne_scratch i) inverse
  | .x i => toggleWord [] i (by simp)
  | .cnot c i ci => toggleWord [c] i (by simp [ci.symm])
  | .toffoli a b i ab ai bi => toggleWord [a,b] i (by simp [ab,ai.symm,bi.symm])

private def atWidth {q : ℕ} (s : Step gates (2^q)) : Local q :=
  Nat.pow_right_injective (by decide : 1 < 2) s.1.dim ▸ s.1.command

private def compileStep {q : ℕ} (s : Step gates (2^q)) : Word (q+2) :=
  gateWord (atWidth s) s.2

/-- The compiler traverses the source word in execution order. -/
def word {q : ℕ} (code : Word q) : Word (q+2) := code.flatMap compileStep

def raw {q : ℕ} (code : Word q) : List RawStep := (word code).map GateStream.rawStep

@[simp] theorem decode_raw {q : ℕ} (code : Word q) :
    (raw code).mapM (decodeStep (q+2)) = some (word code) :=
  OwfCommit.GateStream.validate_word_raw _

private theorem toggleWord_length {q : ℕ} (controls : List (Fin q)) (target : Fin q)
    (distinct : (target::controls).Nodup) (arity : controls.length ≤ 2) :
    (toggleWord controls target distinct).length ≤ 64 :=
  (controlledToggle_length ..).trans (by simpa using Nat.pow_le_pow_left (show controls.length+2 ≤ 4 by omega) 3)

private theorem gateWord_length {q : ℕ} (op : Local q) (inverse : Bool) : (gateWord op inverse).length ≤ 64 := by
  cases op <;> simp only [gateWord,OpeningControlledGateHadamard.word_length,controlledT_length]
  · decide
  · decide
  all_goals exact toggleWord_length _ _ _ (by simp)

theorem word_length {q : ℕ} (code : Word q) : (word code).length ≤ 64 * code.length := by
  induction code with
  | nil => simp [word]
  | cons s rest ih =>
    simp only [word,List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ] at *
    have bound := gateWord_length (atWidth s) s.2
    change (compileStep s).length ≤ 64 at bound
    omega

noncomputable section
open scoped Classical

private theorem toggleWord_entry {q : ℕ} (controls : List (Fin q)) (target : Fin q)
    (distinct : (target::controls).Nodup) (enabled : Bool) (after : Bits (q+2)) (before : Bits q) :
    run (toggleWord controls target distinct) (basis (q+2) after) (basis (q+2) (bits enabled before)) =
      if after = bits enabled (if enabled then update controls target before else before) then 1 else 0 := by
  rw [toggleWord,controlledToggle_entry,bits_enable]
  cases enabled <;> simp [update,List.all_map,Function.comp_def,bits_update]

private theorem h_spectators {q : ℕ} (t : Fin q) (enabled : Bool) (after before : Bits q) :
    (∀ i : Fin (q+2), i ≠ dataWire t → bits enabled after i = bits enabled before i) ↔
      ∀ i : Fin q, i ≠ t → after i = before i := by
  constructor
  · intro h i ne
    simpa using h (dataWire i) ((data_eq i t).not.mpr ne)
  · intro h i
    refine Fin.addCases (fun j ne => ?_) (fun j : Fin 2 => ?_) i
    · simpa using h j (fun same => ne (congrArg dataWire same))
    · fin_cases j <;> simp

private theorem h_disabled {q : ℕ} (t : Fin q) (after before : Bits q) :
    (if ∀ i : Fin q, i ≠ t → after i = before i then
        (1 : Matrix Bool Bool ℂ) (after t) (before t) else 0) =
      (1 : Operator (2^q)) (basis q after) (basis q before) := by
  by_cases same : after = before
  · subst after
    simp
  · by_cases spectator : ∀ i : Fin q, i ≠ t → after i = before i
    · have atTarget : after t ≠ before t := by
        intro eq
        apply same
        funext i
        by_cases hi : i = t
        · simpa [hi] using eq
        · exact spectator i hi
      simp [atTarget,same]
    · simp [spectator,same]

private theorem hStep {q : ℕ} (t : Fin q) (inverse : Bool) :
    step (stepOf (.h t) inverse) = (hadamard t).val := by
  cases inverse
  · rfl
  · rw [step_inverse]
    exact hadamard_adjoint t

private theorem tStepEntry {q : ℕ} (t : Fin q) (inverse : Bool) (a b : Bits q) :
    step (stepOf (.t t) inverse) (basis q a) (basis q b) =
      if a = b then (if inverse then star (tFactor t b) else tFactor t b) else 0 := by
  cases inverse
  · exact t_entry t a b
  · exact t_adjoint_entry t a b

private theorem reversibleStepEntry {q : ℕ} (op : Local q) (g : Toggle (Fin q))
    (denotation : op.denote = reversible g) (inverse : Bool) (a b : Bits q) :
    step (stepOf op inverse) (basis q a) (basis q b) = if a = g.apply b then 1 else 0 := by
  cases inverse
  · rw [step_forward,denotation,reversible_entry]
  · rw [step_inverse,denotation,reversible_adjoint,reversible_entry]

private theorem gateWord_inside {q : ℕ} (op : Local q) (inverse enabled : Bool) (a b : Bits q) :
    run (gateWord op inverse) (basis (q+2) (bits enabled a)) (basis (q+2) (bits enabled b)) =
      (if enabled then step (stepOf op inverse) else 1) (basis q a) (basis q b) := by
  have reflEq (u v : Bits q) : bits enabled u = bits enabled v ↔ u = v := (bits_injective enabled).eq_iff
  cases op with
  | h t =>
    simp only [gateWord,OpeningControlledGateHadamard.entry,bits_enable,bits_data,h_spectators]
    cases enabled
    · change (if ∀ i : Fin q, i ≠ t → a i = b i then
        (1 : Matrix Bool Bool ℂ) (bits false a (dataWire t)) (bits false b (dataWire t)) else 0) = _
      rw [bits_data,bits_data]
      exact h_disabled t a b
    · simp [hStep,h_entry,Subtype.forall]
  | t t =>
    simp only [gateWord,controlledT_entry,bits_enable,bits_data,bits_scratch,reflEq]
    cases enabled
    · simp [Matrix.one_apply]
    · change _ = step (stepOf (.t t) inverse) (basis q a) (basis q b)
      rw [tStepEntry]
      by_cases same : a = b <;> cases value : b t <;> cases inverse <;> simp [same,value,tFactor]
  | x t =>
    simp only [gateWord,toggleWord_entry,reflEq]
    cases enabled
    · simp [Matrix.one_apply]
    · simp [reversibleStepEntry (.x t) (xToggle t) rfl,xToggle,Toggle.apply]
  | cnot c t ct =>
    simp only [gateWord,toggleWord_entry,reflEq]
    cases enabled
    · simp [Matrix.one_apply]
    · simp [reversibleStepEntry (.cnot c t ct) (cxToggle c t ct) rfl,cxToggle,Toggle.apply]
  | toffoli c d t cd ct dt =>
    simp only [gateWord,toggleWord_entry,reflEq]
    cases enabled
    · simp [Matrix.one_apply]
    · simp [reversibleStepEntry (.toffoli c d t cd ct dt) (ccxToggle c d t ct dt) rfl,
        ccxToggle,Toggle.apply]

private theorem gateWord_outside {q : ℕ} (op : Local q) (inverse enabled : Bool)
    (a : Bits (q+2)) (b : Bits q) (outside : ¬ ∃ u, a = bits enabled u) :
    run (gateWord op inverse) (basis (q+2) a) (basis (q+2) (bits enabled b)) = 0 := by
  have ne (u : Bits q) : a ≠ bits enabled u := fun same => outside ⟨u,same⟩
  cases op with
  | h t =>
    have spectators : ¬ ∀ i : Fin (q+2), i ≠ dataWire t → a i = bits enabled b i := by
      intro h
      apply outside
      exact (bits_characterize enabled a).mpr
        ⟨(h _ (data_ne_enable t).symm).trans (bits_enable ..),
          (h _ (data_ne_scratch t).symm).trans (bits_scratch ..)⟩
    simp only [gateWord,OpeningControlledGateHadamard.entry,ite_eq_right spectators]
  | t t => simp only [gateWord,controlledT_entry,ite_eq_right (ne b)]
  | x t => simp only [gateWord,toggleWord_entry,ite_eq_right (ne _)]
  | cnot c t ct => simp only [gateWord,toggleWord_entry,ite_eq_right (ne _)]
  | toffoli c d t cd ct dt => simp only [gateWord,toggleWord_entry,ite_eq_right (ne _)]

open private OwfCommit.NativeResponseSectors.multiply_insert OwfCommit.NativeResponseSectors.insert_mul_entry
  OwfCommit.NativeResponseSectors.insert_mul_outside from OwfCommit.Extraction.NativeResponseSectors

local notation "J[" b "]" => ProverResponseLaw.insert (encoding b)

private theorem step_initialized {q : ℕ} (s : Step gates (2^q)) (enabled : Bool) :
    run (compileStep s) * J[enabled] = J[enabled] * (if enabled then step s else 1) := by
  obtain ⟨⟨w,dim,op⟩,inverse⟩ := s
  have same : w = q := Nat.pow_right_injective (by decide : 1 < 2) dim
  subst w
  change run (gateWord op inverse) * J[enabled] = J[enabled] * (if enabled then step (stepOf op inverse) else 1)
  ext i j : 1
  obtain ⟨b,rfl⟩ := (basis q).surjective j
  obtain ⟨a,rfl⟩ := (basis (q+2)).surjective i
  rw [OwfCommit.NativeResponseSectors.multiply_insert,encoding_at]
  by_cases inside : ∃ u, a = bits enabled u
  · obtain ⟨u,rfl⟩ := inside
    rw [← encoding_at, OwfCommit.NativeResponseSectors.insert_mul_entry, encoding_at]
    exact gateWord_inside op inverse enabled u b
  · rw [OwfCommit.NativeResponseSectors.insert_mul_outside]
    · exact gateWord_outside op inverse enabled a b inside
    · rintro ⟨k,same⟩
      obtain ⟨u,rfl⟩ := (basis q).surjective k
      exact inside ⟨u,(basis _).injective (same.symm.trans (encoding_at enabled u))⟩

/-- Every initialized column is exact, including the zero entries outside
its sector. Both enable values return the scratch wire to zero. -/
theorem initialized {q : ℕ} (code : Word q) (enabled : Bool) :
    run (word code) * J[enabled] = J[enabled] * (if enabled then run code else 1) := by
  induction code with
  | nil => simp [word,run]
  | cons s rest ih =>
    change run (compileStep s ++ word rest) * J[enabled] = _
    rw [run_append,Matrix.mul_assoc,step_initialized,← Matrix.mul_assoc,ih,Matrix.mul_assoc]
    cases enabled <;> simp [run]

/-- The enable wire can itself be in superposition. Both branches use a
single physical word, so their relative phase is preserved. -/
theorem coherent {q d : ℕ} (code : Word q) (idle active : Matrix (Fin (2^q)) (Fin d) ℂ) :
    let inactive := ProverResponseLaw.insert (encoding (q := q) false)
    let enabled := ProverResponseLaw.insert (encoding (q := q) true)
    run (word code) * (inactive * idle + enabled * active) = inactive * idle + enabled * (run code * active) := by
  dsimp only
  rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,initialized code false,initialized code true]
  simp [Matrix.mul_assoc]

/-- Exact action also holds when the answer memory is entangled with a
reference register that the controlled word does not address. -/
theorem initialized_reference {q : ℕ} (code : Word q) (enabled : Bool) (r : ℕ) :
    RewindCircuit.extend r (run (word code)) * RewindCircuit.extend r J[enabled] =
      RewindCircuit.extend r J[enabled] * RewindCircuit.extend r (if enabled then run code else 1) := by
  rw [← RewindCircuit.extend_mul,← RewindCircuit.extend_mul,initialized]

end
end OwfCommit.OpeningNativeControl
