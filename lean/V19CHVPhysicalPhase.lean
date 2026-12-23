import V19FiniteFlagPhase

/-! The exact response test used by the CHV rewind projector. The caller
supplies the addressed binary reply and the row wires selected by the
current target. The comparison is uncomputed before returning. -/
namespace OwfCommit.V19CHVPhysicalPhase

open ClassicalInteraction InteractiveHashing Matrix RewindCircuit SimulatorCost
open V19FiniteGateSet V19FiniteFlagPhase V19SZKPhaseToggle

private def xorToggle {q : ℕ} (flag : Fin q) (control : {i : Fin q // i ≠ flag}) : Toggle (Fin q) :=
  ⟨[control.val],flag,by simp,by simpa using Ne.symm control.property⟩

def parity {q : ℕ} {flag : Fin q} (raw : Bits q) (controls : List {i : Fin q // i ≠ flag}) : Bool :=
  controls.foldr (fun i acc => xor (raw i.val) acc) false

private theorem parity_congr {q : ℕ} {flag : Fin q} (a b : Bits q)
    (same : ∀ i, i ≠ flag → a i = b i) (controls : List {i : Fin q // i ≠ flag}) :
    parity a controls = parity b controls := by
  induction controls with
  | nil => rfl
  | cons c rest ih =>
    change xor (a c.val) (parity a rest) = xor (b c.val) (parity b rest)
    rw [same _ c.property,ih]

private theorem compute_flag {q : ℕ} {flag : Fin q} (controls : List {i : Fin q // i ≠ flag})
    (x : Bits q) :
    execute (controls.map (xorToggle flag)) x flag = xor (x flag) (parity x controls) := by
  induction controls generalizing x with
  | nil => simp [V19SZKPhaseToggle.execute,parity]
  | cons c rest ih =>
    let x' := (xorToggle flag c).apply x
    change execute (rest.map (xorToggle flag)) x' flag = xor (x flag) (xor (x c.val) (parity x rest))
    have same : ∀ i, i ≠ flag → x' i = x i := by
      intro i ne
      exact update_other [c.val] flag x ne
    have atFlag : x' flag = xor (x flag) (x c.val) := by
      simp [x',xorToggle,Toggle.apply,V19SZKPhaseToggle.update]
    rw [ih,parity_congr x' x same,atFlag,Bool.xor_assoc]

private def targetWires {q : ℕ} {flag : Fin q} :
    {w : ℕ} → (Fin w → {i : Fin q // i ≠ flag}) → Bits w → List {i : Fin q // i ≠ flag}
  | 0, _, _ => []
  | _+1, wires, y =>
      let tail := targetWires (Fin.tail wires) (Fin.tail y)
      if y 0 then wires 0 :: tail else tail

private theorem targetWires_length {q : ℕ} {flag : Fin q} :
    ∀ {w : ℕ} (wires : Fin w → {i : Fin q // i ≠ flag}) (y : Bits w),
      (targetWires wires y).length ≤ w
  | 0, _, _ => Nat.zero_le _
  | _+1, wires, y => by
      simp only [targetWires]
      split
      · exact Nat.succ_le_succ (targetWires_length _ _)
      · exact (targetWires_length _ _).trans (Nat.le_succ _)

private theorem parity_targetWires {q : ℕ} {flag : Fin q} (x : Bits q) :
    ∀ {w : ℕ} (wires : Fin w → {i : Fin q // i ≠ flag}) (y : Bits w),
      parity x (targetWires wires y) = innerProduct (fun i => x (wires i).val) y
  | 0, _, _ => rfl
  | _+1, wires, y => by
    change parity x (if y 0 then wires 0 :: targetWires (Fin.tail wires) (Fin.tail y)
      else targetWires (Fin.tail wires) (Fin.tail y)) =
      xor (x (wires 0).val && y 0) (innerProduct (fun i => x ((Fin.tail wires) i).val) (Fin.tail y))
    rw [← parity_targetWires x (Fin.tail wires) (Fin.tail y)]
    cases y 0 <;> simp [parity]

private def rowControls {q w : ℕ} {flag : Fin q} (wires : Fin w → {i : Fin q // i ≠ flag})
    (reply noise : {i : Fin q // i ≠ flag}) (y : Bits (w+1)) :
    List {i : Fin q // i ≠ flag} :=
  reply :: noise :: targetWires wires (Fin.tail y)

def responseCompatible {q w : ℕ} {flag : Fin q} (x : Bits q)
    (wires : Fin w → {i : Fin q // i ≠ flag}) (reply noise : {i : Fin q // i ≠ flag})
    (y : Bits (w+1)) : Bool :=
  x reply.val == xor (innerProduct (cons true (fun i => x (wires i).val)) y) (x noise.val)

private theorem rowControls_compatible {q w : ℕ} {flag : Fin q} (x : Bits q)
    (wires : Fin w → {i : Fin q // i ≠ flag}) (reply noise : {i : Fin q // i ≠ flag})
    (y : Bits (w+1)) :
    (parity x (rowControls wires reply noise y) == y 0) = responseCompatible x wires reply noise y := by
  change (xor (x reply.val) (xor (x noise.val) (parity x (targetWires wires (Fin.tail y)))) == y 0) = _
  rw [parity_targetWires]
  simp only [responseCompatible,innerProduct,Fin.cons_zero,Bool.true_and,Fin.tail_cons]
  cases x reply.val <;> cases x noise.val <;> cases y 0 <;>
    cases innerProduct (fun i => x (wires i).val) (Fin.tail y) <;> rfl

private def comparison {q : ℕ} (flag : Fin q) (controls : List {i : Fin q // i ≠ flag})
    (pivot : Bool) : List (Toggle (Fin q)) :=
  (if pivot then [] else [xToggle flag]) ++ controls.map (xorToggle flag)

private theorem comparison_flag {q : ℕ} (flag : Fin q) (controls : List {i : Fin q // i ≠ flag})
    (pivot : Bool) (x : Bits q) :
    execute (comparison flag controls pivot) x flag = xor (x flag) (parity x controls == pivot) := by
  cases pivot
  · change execute (controls.map (xorToggle flag)) ((xToggle flag).apply x) flag =
      xor (x flag) (parity x controls == false)
    have same : ∀ j, j ≠ flag → (xToggle flag).apply x j = x j := fun j ne =>
      update_other [] flag x ne
    rw [compute_flag,parity_congr _ x same]
    simp only [xToggle,Toggle.apply,V19SZKPhaseToggle.update,List.all_nil,Function.update_self]
    cases x flag <;> cases parity x controls <;> rfl
  · change execute (controls.map (xorToggle flag)) x flag = xor (x flag) (parity x controls == true)
    rw [compute_flag]
    cases parity x controls <;> rfl

private theorem xorToggles_preserve {q : ℕ} (flag : Fin q)
    (controls : List {i : Fin q // i ≠ flag}) (x : Bits q) {i : Fin q} (other : i ≠ flag) :
    execute (controls.map (xorToggle flag)) x i = x i := by
  induction controls generalizing x with
  | nil => rfl
  | cons c rest ih =>
    change execute (rest.map (xorToggle flag)) ((xorToggle flag c).apply x) i = x i
    rw [ih]
    exact update_other [c.val] flag x other

private theorem comparison_preserve {q : ℕ} (flag : Fin q)
    (controls : List {i : Fin q // i ≠ flag}) (pivot : Bool) (x : Bits q) {i : Fin q}
    (other : i ≠ flag) : execute (comparison flag controls pivot) x i = x i := by
  cases pivot
  · change execute (controls.map (xorToggle flag)) ((xToggle flag).apply x) i = x i
    rw [xorToggles_preserve _ _ _ other]
    exact update_other [] flag x other
  · exact xorToggles_preserve _ _ _ other

/-- Encode the physical response comparison using X, CNOT and two T
operations. Reversing the compute stage cleans the comparison wire. -/
def compareRaw {q : ℕ} (flag : Fin q) (controls : List {i : Fin q // i ≠ flag})
    (pivot : Bool) : List RawStep :=
  let forward := (if pivot then [] else [⟨.x flag.val,false⟩]) ++
    controls.map (fun c => ⟨.cnot c.val.val flag.val,false⟩)
  forward ++ markRaw flag ++ (forward.reverse.map fun s => {s with inverse := true})

private def reverseRaw (word : List RawStep) : List RawStep :=
  word.reverse.map fun s => {s with inverse := !s.inverse}

private theorem decode_reverseRaw {q : ℕ} (raw : List RawStep) (word : WireWord q)
    (decoded : raw.mapM (decodeStep q) = some word) :
    (reverseRaw raw).mapM (decodeStep q) = some (backward word) := by
  induction raw generalizing word with
  | nil =>
    change some [] = some word at decoded
    injection decoded with assigned
    subst word
    rfl
  | cons head tail ih =>
    cases one : decodeStep q head with
    | none => simp [List.mapM_cons,one] at decoded
    | some first =>
      cases rest : tail.mapM (decodeStep q) with
      | none => simp [List.mapM_cons,one,rest] at decoded
      | some suffix =>
        simp only [List.mapM_cons,one,rest] at decoded
        change some (first :: suffix) = some word at decoded
        injection decoded with assigned
        subst word
        have reverseHead : decodeStep q {head with inverse := !head.inverse} = some (first.1,!first.2) := by
          rcases head with ⟨g,b⟩
          cases parse : decode q g with
          | none => simp [decodeStep,parse] at one
          | some out =>
            have equal : stepOf out b = first := by simpa [decodeStep,parse] using one
            subst first
            simp [decodeStep,parse,stepOf]
        simp only [reverseRaw,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.mapM_append,
          List.mapM_cons,List.mapM_nil,reverseHead,backward]
        rw [show (tail.reverse.map fun s => {s with inverse := !s.inverse}).mapM (decodeStep q) =
          some (backward suffix) from ih suffix rest]
        simp [backward]

def rowRewindRaw {q w : ℕ} (query : List RawStep) (flag : Fin q)
    (wires : Fin w → {i : Fin q // i ≠ flag}) (reply noise : {i : Fin q // i ≠ flag})
    (y : Bits (w+1)) : List RawStep :=
  query ++ compareRaw flag (rowControls wires reply noise y) (y 0) ++ reverseRaw query

def recordSignRaw {q : ℕ} (query : List RawStep) (reply : Fin q) : List RawStep :=
  query ++ markRaw reply ++ markRaw reply ++ reverseRaw query

noncomputable section
open scoped Classical

/-- The flag starts clean in a CHV query. The phase selects compatible
outputs when the target's known pivot bit equals the parity of the row's
selected bits, the sender reply and the noise coin. -/
def compare {q : ℕ} (flag : Fin q) (controls : List {i : Fin q // i ≠ flag}) (pivot : Bool) : WireWord q :=
  computePhase (reversibleWord (comparison flag controls pivot)) flag

@[simp] theorem compare_length {q : ℕ} (flag : Fin q) (controls : List {i : Fin q // i ≠ flag})
    (pivot : Bool) : (compare flag controls pivot).length ≤ 2*controls.length+4 := by
  cases pivot
  · simp [compare,comparison]
    omega
  · simp [compare,comparison]

@[simp] theorem decode_compareRaw {q : ℕ} (flag : Fin q)
    (controls : List {i : Fin q // i ≠ flag}) (pivot : Bool) :
    (compareRaw flag controls pivot).mapM (decodeStep q) = some (compare flag controls pivot) := by
  have code := decode_computeRaw (comparison flag controls pivot) flag
  unfold compare
  rw [← code]
  congr 1
  cases pivot <;>
    simp [compareRaw,computeRaw,reversibleRaw,comparison,lowerToggle,xorToggle,xToggle,
      Local.raw,List.map_map,Function.comp_def,List.map_reverse]

theorem compare_exact {q : ℕ} (flag : Fin q) (controls : List {i : Fin q // i ≠ flag}) (pivot : Bool) :
    run (compare flag controls pivot) = logicalPhase (fun i =>
      let x := (basis q).symm i
      xor (x flag) (parity x controls == pivot)) := by
  unfold compare
  rw [computePhase_exact]
  congr 1
  funext i
  exact comparison_flag flag controls pivot _

/-- Coherent measurement of the triangular response predicate XORs the
location of the outcome bit and preserves every other wire. -/
def rowResponseToggle {q w : ℕ} (flag : Fin q)
    (wires : Fin w → {i : Fin q // i ≠ flag}) (reply noise : {i : Fin q // i ≠ flag})
    (y : Bits (w+1)) : WireWord q :=
  reversibleWord (comparison flag (rowControls wires reply noise y) (y 0))

open private OwfCommit.V19FiniteFlagPhase.execPerm_apply from V19FiniteFlagPhase

theorem rowResponseToggle_column {q w : ℕ} (flag : Fin q)
    (wires : Fin w → {i : Fin q // i ≠ flag}) (reply noise : {i : Fin q // i ≠ flag})
    (y : Bits (w+1)) (out x : Bits q) :
    run (rowResponseToggle flag wires reply noise y) (basis q out) (basis q x) =
      if out = Function.update x flag (xor (x flag) (responseCompatible x wires reply noise y)) then 1 else 0 := by
  let code := comparison flag (rowControls wires reply noise y) (y 0)
  have state : execute code x =
      Function.update x flag (xor (x flag) (responseCompatible x wires reply noise y)) := by
    funext i
    by_cases eq : i = flag
    · subst i
      rw [Function.update_self,comparison_flag,rowControls_compatible]
    · rw [Function.update_of_ne eq,comparison_preserve _ _ _ _ eq]
  change run (reversibleWord code) _ _ = _
  rw [reversibleWord_exact]
  simp [V19SZKPhaseColumns.column,Equiv.permCongr_apply,
    OwfCommit.V19FiniteFlagPhase.execPerm_apply,state]

/-- Conjugating the response comparison by the supplied coherent query
produces the phase on the pulled-back CHV response projector. -/
def rewindPhase {q : ℕ} (query : WireWord q) (flag : Fin q)
    (controls : List {i : Fin q // i ≠ flag}) (pivot : Bool) : WireWord q :=
  query ++ compare flag controls pivot ++ backward query

theorem rewindPhase_length {q : ℕ} (query : WireWord q) (flag : Fin q)
    (controls : List {i : Fin q // i ≠ flag}) (pivot : Bool) :
    (rewindPhase query flag controls pivot).length ≤ 2*query.length+2*controls.length+4 := by
  have bound := compare_length flag controls pivot
  simp only [rewindPhase,List.length_append,backward,List.length_map,List.length_reverse]
  omega

theorem rewindPhase_exact {q : ℕ} (query : WireWord q) (flag : Fin q)
    (controls : List {i : Fin q // i ≠ flag}) (pivot : Bool) :
    run (rewindPhase query flag controls pivot) =
      (run query)ᴴ * logicalPhase (fun i =>
        let x := (basis q).symm i
        xor (x flag) (parity x controls == pivot)) * run query := by
  simp only [rewindPhase,run_append,run_backward,compare_exact,Matrix.mul_assoc]

/-- With the comparison flag held at zero, the pulled-back phase acts
according to the response predicate. The embedding can include an
arbitrary reference and noncomputational sender columns. -/
theorem rewindPhase_intertwines {q d : ℕ} (query : WireWord q) (flag : Fin q)
    (controls : List {i : Fin q // i ≠ flag}) (pivot : Bool) (E : Rect d (2^q))
    (compatible : Fin d → Bool)
    (clean : ∀ i j, (run query * E) i j ≠ 0 → (basis q).symm i flag = false)
    (carried : Carries (run query * E) (fun i => parity ((basis q).symm i) controls == pivot) compatible) :
    run (rewindPhase query flag controls pivot) * E = E * logicalPhase compatible := by
  let U := run query
  have unitary : Uᴴ * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_unitaryGroup_iff.mpr (run_unitary query))
  have flagging : Carries (U * E) (fun i => xor ((basis q).symm i flag)
      (parity ((basis q).symm i) controls == pivot)) compatible := by
    intro i j supported
    simp only [clean i j supported,Bool.false_xor]
    exact carried i j supported
  rw [rewindPhase_exact,Matrix.mul_assoc,Matrix.mul_assoc,logicalPhase_intertwines _ _ _ flagging,
    ← Matrix.mul_assoc Uᴴ,← Matrix.mul_assoc Uᴴ,unitary,Matrix.one_mul]

/-- Use the actual triangular receiver row and its target suffix. -/
def rowRewindPhase {q w : ℕ} (query : WireWord q) (flag : Fin q)
    (wires : Fin w → {i : Fin q // i ≠ flag}) (reply noise : {i : Fin q // i ≠ flag})
    (y : Bits (w+1)) : WireWord q :=
  rewindPhase query flag (rowControls wires reply noise y) (y 0)

theorem decode_rowRewindRaw {q w : ℕ} {raw : List RawStep} {query : WireWord q}
    (decoded : raw.mapM (decodeStep q) = some query) (flag : Fin q)
    (wires : Fin w → {i : Fin q // i ≠ flag}) (reply noise : {i : Fin q // i ≠ flag})
    (y : Bits (w+1)) :
    (rowRewindRaw raw flag wires reply noise y).mapM (decodeStep q) =
      some (rowRewindPhase query flag wires reply noise y) := by
  simp [rowRewindRaw,rowRewindPhase,rewindPhase,decoded,decode_reverseRaw raw query decoded]

theorem rowRewindPhase_length {q w : ℕ} (query : WireWord q) (flag : Fin q)
    (wires : Fin w → {i : Fin q // i ≠ flag}) (reply noise : {i : Fin q // i ≠ flag})
    (y : Bits (w+1)) :
    (rowRewindPhase query flag wires reply noise y).length ≤ 2*query.length+2*w+8 := by
  have used := targetWires_length wires (Fin.tail y)
  have size := rewindPhase_length query flag (rowControls wires reply noise y) (y 0)
  simp only [rowControls,List.length_cons] at size
  exact size.trans (by omega)

theorem rowRewindPhase_exact {q w : ℕ} (query : WireWord q) (flag : Fin q)
    (wires : Fin w → {i : Fin q // i ≠ flag}) (reply noise : {i : Fin q // i ≠ flag})
    (y : Bits (w+1)) :
    run (rowRewindPhase query flag wires reply noise y) =
      (run query)ᴴ * logicalPhase (fun i =>
        let x := (basis q).symm i
        xor (x flag) (responseCompatible x wires reply noise y)) * run query := by
  unfold rowRewindPhase
  simp only [rewindPhase_exact,rowControls_compatible]

/-- The phase in CHV Fourier recording is a sign, implemented by four T
gates on the binary response between a query and its reverse. -/
def recordSign {q : ℕ} (query : WireWord q) (reply : Fin q) : WireWord q :=
  query ++ mark reply ++ mark reply ++ backward query

theorem decode_recordSignRaw {q : ℕ} {raw : List RawStep} {query : WireWord q}
    (decoded : raw.mapM (decodeStep q) = some query) (reply : Fin q) :
    (recordSignRaw raw reply).mapM (decodeStep q) = some (recordSign query reply) := by
  simp [recordSignRaw,recordSign,decoded,decode_reverseRaw raw query decoded]

theorem recordSign_length {q : ℕ} (query : WireWord q) (reply : Fin q) :
    (recordSign query reply).length = 2*query.length+4 := by
  simp [recordSign,backward]
  omega

theorem recordSign_exact {q : ℕ} (query : WireWord q) (reply : Fin q) :
    run (recordSign query reply) =
      (run query)ᴴ * Matrix.diagonal (fun i => if (basis q).symm i reply then (-1 : ℂ) else 1) * run query := by
  simp only [recordSign,run_append,run_backward,mark_exact]
  have sign : logicalPhase (fun i => (basis q).symm i reply) * logicalPhase (fun i => (basis q).symm i reply) =
      Matrix.diagonal (fun i => if (basis q).symm i reply then (-1 : ℂ) else 1) := by
    rw [logicalPhase_diagonal,Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    cases h : (basis q).symm i reply <;> simp [phaseValue,h,Complex.I_mul_I]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc (logicalPhase _),sign]

end
end OwfCommit.V19CHVPhysicalPhase
