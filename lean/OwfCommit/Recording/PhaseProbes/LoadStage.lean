import OwfCommit.Recording.PhaseProbes.LoadBits

/-! Load all input-validity and data wires, coherently evaluate the
predicate, and erase the loaded register on every admitted basis column. -/
namespace OwfCommit.PhaseProbeLoad
open SimulatorCost FiniteGateSet Matrix PhaseProbeUniform
open PhaseProbePhase (q frame circuit)
open RowSynthesisMoments (phase)
open CircuitWiring (rename run_rename)
open VerifierInputWalk (Steps)
open ReversibleTransducerIO (inputWire inputCode inputCode_wire)
open private OwfCommit.ReversibleTransducerIO.inputCoord from OwfCommit.Machines.ReversibleTransducerIO
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {d m n : ℕ}

def source (address : Fin m → Address d) (n : ℕ) (i : Fin n) : Address d :=
  if i.val < m then .inl true else
  if h : i.val-m < m then address ⟨i.val-m,h⟩ else .inl false

theorem supplied (address : Fin m → Address d) (x : Bits d) (j : ℕ) (h : j < 2*m) :
    read (source address (2*m) ⟨j,h⟩) x = inputCode m (packet address x) ⟨j,h⟩ := by
  suffices ∀ i : Fin (2*m), read (source address (2*m) i) x = inputCode m (packet address x) i from
    this ⟨j,h⟩
  intro i
  obtain ⟨k,rfl⟩ := (OwfCommit.ReversibleTransducerIO.inputCoord m).surjective i
  cases k with
  | inl t =>
    change read (source address (2*m) (inputWire m t false)) x =
      inputCode m (packet address x) (inputWire m t false)
    have v : (inputWire m t false).val = t.val := rfl
    rw [inputCode_wire]
    simp [source,v,t.isLt,read,packet,ReversibleTransducerStep.readCell]
  | inr t =>
    change read (source address (2*m) (inputWire m t true)) x =
      inputCode m (packet address x) (inputWire m t true)
    have v : (inputWire m t true).val = m+t.val := rfl
    rw [inputCode_wire]
    simp [source,v,t.isLt,read,packet,ReversibleTransducerStep.readCell]

theorem loaded (S : SignMachine) (address : Fin m → Address d) (x : Bits d) :
    (fun i => read (source address (q S.machine m) i) x) =
      frame S.machine m (packet address x) false := by
  funext i
  simp only [frame,GateArithmeticXor.registers,ReversibleTransducerSchedule.initialBits]
  by_cases e : i.val < 2*m
  · rw [dite_eq_left e,← supplied]
    rfl
  · simp [e,source,show ¬ i.val < m by omega,show ¬ i.val-m < m by omega,read]

def suffix (d n : ℕ) : Fin n ↪ Fin (d+n) where
  toFun := Fin.natAdd d
  inj' := fun _ _ h => by simpa using h

theorem lifted (W : Steps n) (x : Bits d) (w : Bits n) (z : ℂ)
    (ok : ∀ j, run W j (basis _ w) = if j = basis _ w then z else 0)
    (i : Fin (2^(d+n))) :
    run (rename (suffix d n) W) i (basis _ (Fin.append x w)) =
      if i = basis _ (Fin.append x w) then z else 0 := by
  obtain ⟨y,rfl⟩ := (basis (d+n)).surjective i
  have a : Fin.append x w ∘ suffix d n = w := by funext t; simp [suffix]
  simp only [run_rename,a,ok,(basis _).injective.eq_iff]
  by_cases h : y = Fin.append x w
  · subst y
    simp [a]
  · rw [ite_eq_right h]
    split
    · rename_i e
      apply ite_eq_right
      intro t
      apply h
      funext j
      by_cases k : j ∈ Set.range (suffix d n)
      · obtain ⟨l,rfl⟩ := k
        exact congrFun (t.trans a.symm) l
      · exact e j k
    · rfl

theorem conjugate (L W : Steps n) (x y : Fin (2^n)) (z : ℂ)
    (load : ∀ j, run L j x = if j = y then 1 else 0)
    (ok : ∀ j, run W j y = if j = y then z else 0) (i : Fin (2^n)) :
    run (L ++ W ++ backward L) i x = if i = x then z else 0 := by
  have erase : run (backward L) i y = if i = x then 1 else 0 := by
    have H := run_unitary (backward L)
    rw [run_backward,conjTranspose_conjTranspose] at H
    have v := congrArg (fun A : Matrix _ _ ℂ => A i x) H
    simpa [Matrix.mul_apply,load,mul_ite,Matrix.one_apply,run_backward] using v
  rw [run_append,run_append,← Matrix.mul_assoc]
  simp [Matrix.mul_apply,load,mul_ite,ok,erase]

variable (S : SignMachine) (address : Fin m → Address d)

def stage : Steps (d + q S.machine m) :=
  let L := load (source address (q S.machine m))
  L ++ rename (suffix d (q S.machine m)) (circuit S.machine m) ++ backward L

theorem entry (x : Bits d) {b : Bool} (h : S.Reads (packet address x) b)
    (i : Fin (2^(d+q S.machine m))) :
    run (stage S address) i (basis _ (blank x (q S.machine m))) =
      if i = basis _ (blank x (q S.machine m)) then (phase b : ℂ) else 0 := by
  apply conjugate _ _ _ _ _ (load_entry (source address (q S.machine m)) x)
  rw [loaded]
  exact lifted (circuit S.machine m) _ _ _ (S.action h List.length_ofFn)

end
end OwfCommit.PhaseProbeLoad
