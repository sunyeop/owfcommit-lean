import OwfCommit.Recording.TrialSubspace.Align
import OwfCommit.Recording.RootCircuit.Dual
import OwfCommit.Recording.RepairOperations.Pull
import OwfCommit.Extraction.TerminalLift.Layout

/-! Closure of the retained-register observable relation under sampling,
native sender actions, branch selection and fresh suffixes. -/
namespace OwfCommit.TerminalLiftSource
open Matrix ClassicalInteraction NativeSenderOpening ProverInstruments
open HeavyWorkspaceSender TrialSubspace.Bank PublicHashKey RepairOperation
open MeasuredProgramPlan EffectBound HeavyParentInstrument RootCircuitDual
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

open InstrumentComposition
open TrialDilation (halt Terminal before beforeSuffix destination)
open CompilerTarget

section Operations
variable {X Y : Type} [Fintype X] [Fintype Y] {d w : ℕ} (L : Layout d w)

theorem act (J : Instrument X d) : Factors L J (instrument L J) := by
  intro A
  change (∑ x, ∑ i, (L.extend L (J.kraus x i))ᴴ * L.extend L (A x) * L.extend L (J.kraus x i)) =
    L.extend L (ipull J A)
  simp only [Layout.extend_adj,← Layout.extend_mul,← Layout.extend_sum,ipull]

theorem halt_pull (x : X) (A : X → Operator d) : ipull (halt x d) A = A x := by
  change (∑ y : X, ∑ _ : Fin 1, (if y = x then (1 : Operator d) else 0)ᴴ *
    A y * (if y = x then 1 else 0)) = _
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · simp
  · intro y _ ne
    simp [ne]

theorem aborted (x : X) : Factors L (halt x d) (halt x L.dim) := by
  intro A
  rw [halt_pull,halt_pull]

theorem sampled (μ : PMF X) : Factors L (sample μ d) (sample μ L.dim) := by
  intro A
  rw [ipull_sample,ipull_sample,map_sum]
  apply Finset.sum_congr rfl
  intro x _
  change (μ x).toReal • L.extend L (A x) = L.extend L ((μ x).toReal • A x)
  ext i j : 1
  simp [Layout.extend,Complex.real_smul,mul_assoc]

theorem chain {I : Instrument X d} {I' : Instrument X L.dim} (ok : Factors L I I')
    {J : X → Instrument Y d} {J' : X → Instrument Y L.dim}
    (next : ∀ x, Factors L (J x) (J' x)) :
    Factors L (thenBranch I J) (thenBranch I' J') := by
  intro A
  rw [ipull_then,ipull_then]
  simp_rw [fun x => next x A]
  exact ok _

theorem mixed (μ : PMF X) {J : X → Instrument Y d} {J' : X → Instrument Y L.dim}
    (next : ∀ x, Factors L (J x) (J' x)) :
    Factors L (mix μ J) (mix μ J') :=
  chain L (sampled L μ) next

theorem padded {I : Instrument X d} {K : Instrument X L.dim}
    (ok : Factors L I K) (width : X → ℕ) (fits : ∀ x, K.rank x ≤ width x) :
    Factors L I (HeavyCommonWorkspace.pad K width fits) := by
  intro A
  rw [← ok]
  apply trace_ext
  intro ρ
  rw [trace_pull,trace_pull]
  apply Finset.sum_congr rfl
  intro x _
  exact congrArg (fun T => (up L (A x) * T).trace) (HeavyCommonWorkspace.branch K width fits x ρ)

end Operations

section Continuation
variable {X : Type} [Fintype X] (C : Circuit) {w : ℕ}
  (L : Layout C.memory w) (O : Layout C.output w) (z : Fin w)
  {P : BitProtocol} {n : ℕ} (abort : X) (live : Transcript → Bool)

local notation "B" => circuit C L O z

theorem routed {T : Terminal (C := C) (P := P) (n := n) (X := X)}
    {U : Terminal (C := circuit C L O z) (P := P) (n := n) (X := X)}
    (ok : ∀ a t c, Factors L (T a t c) (U a t c)) (a : Bits (P.receiverCoins n))
    (r : Option (Transcript × C.Control)) :
    Factors L (TrialDilation.route (C := C) (P := P) (n := n) abort T a r)
      (TrialDilation.route (C := B) (P := P) (n := n) abort U a r) := by
  rcases r with _ | ⟨t,c⟩
  · exact aborted L abort
  · exact ok a t c

theorem prior {T : Terminal (C := C) (P := P) (n := n) (X := X)}
    {U : Terminal (C := circuit C L O z) (P := P) (n := n) (X := X)}
    (ok : ∀ a t c, Factors L (T a t c) (U a t c)) (j : ℕ)
    (a : Bits (P.receiverCoins n)) (t : Transcript) (c : C.Control) :
    Factors L (before (C := C) (P := P) (n := n) abort live T j a t c)
      (before (C := B) (P := P) (n := n) abort live U j a t c) := by
  unfold before
  apply chain L (act L (C.send j t c).instrument)
  intro x
  exact routed C L O z (P := P) (n := n) abort (T := T) (U := U) ok a
    (destination (C := C) (P := P) (n := n) live a t ((C.send j t c).report x))

theorem suffix {T : Terminal (C := C) (P := P) (n := n) (X := X)}
    {U : Terminal (C := circuit C L O z) (P := P) (n := n) (X := X)}
    (ok : ∀ a t c, Factors L (T a t c) (U a t c)) (offset len : ℕ)
    (a : Bits (P.receiverCoins n)) (t : Transcript) (c : C.Control) :
    Factors L (beforeSuffix (C := C) (P := P) (n := n) abort live offset len T a t c)
      (beforeSuffix (C := B) (P := P) (n := n) abort live offset len U a t c) := by
  induction len generalizing T U with
  | zero => exact ok a t c
  | succ len ih =>
    rw [beforeSuffix,beforeSuffix]
    exact ih (prior C L O z (P := P) (n := n) abort live (T := T) (U := U) ok _)

end Continuation
end
end OwfCommit.TerminalLiftSource
