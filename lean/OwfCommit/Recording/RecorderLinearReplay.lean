import OwfCommit.Recording.SourceStopExecution
import OwfCommit.Recording.SourceRootReadout

/-!
# Linear replay of recorder trajectories

Track a subnormalized operator for the running state and a scalar for the halted probability.
The path probabilities respect mixtures and agree under embeddings that preserve the local
transitions and total mass.
-/
namespace OwfCommit.RecorderLinearReplay

open SourceStopExecution SourceStopExecution.Recorder Matrix
open scoped Classical ENNReal ComplexOrder
noncomputable section

variable {d padded : ℕ} {O : Type}

/-- Carry the active density block and the scalar mass of histories that
have stopped. A stopped history never needs its normalized posterior. -/
abbrev Blocks (d : ℕ) := Operator d × ℝ

def Blocks.ofMemory (s : Memory d) : Blocks d :=
  if s.alive then (s.state.density,0) else (0,1)

private def traceReal : Operator d →ₗ[ℝ] ℝ where
  toFun ρ := ρ.trace.re
  map_add' x y := by simp only [Matrix.trace_add, Complex.add_re]
  map_smul' a x := by
    simp only [Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, smul_eq_mul,
      RingHom.id_apply]

def Blocks.mass : Blocks d →ₗ[ℝ] ℝ :=
  traceReal.comp (LinearMap.fst ℝ (Operator d) ℝ) + LinearMap.snd ℝ (Operator d) ℝ

@[simp] theorem Blocks.mass_ofMemory (s : Memory d) : Blocks.mass (Blocks.ofMemory s) = 1 := by
  cases h : s.alive <;>
    simp [Blocks.ofMemory, Blocks.mass, traceReal, h, s.state.normalized]

/-- Embed a component in a padded private basis while preserving the
halted mass. A coordinate injection may reserve a distinct basis block for
each public context or saved classical coin value. -/
def Blocks.embed {e : ℕ} (V : RewindCircuit.Rect d e) : Blocks d →ₗ[ℝ] Blocks e :=
  let quantum : Operator d →ₗ[ℝ] Operator e := {
    toFun := fun ρ => V * ρ * Vᴴ
    map_add' := by intro ρ σ; simp only [Matrix.mul_add, Matrix.add_mul]
    map_smul' := by
      intro a ρ
      simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  (quantum.comp (LinearMap.fst ℝ (Operator d) ℝ)).prod (LinearMap.snd ℝ (Operator d) ℝ)

private theorem embed_trace {e : ℕ} (V : RewindCircuit.Rect d e) (isometry : Vᴴ * V = 1)
    (ρ : Operator d) : (V * ρ * Vᴴ).trace = ρ.trace := by
  rw [Matrix.trace_mul_cycle, isometry, Matrix.one_mul]

theorem Blocks.mass_embed {e : ℕ} (V : RewindCircuit.Rect d e) (isometry : Vᴴ * V = 1)
    (b : Blocks d) : Blocks.mass (Blocks.embed V b) = Blocks.mass b := by
  change (V * b.1 * Vᴴ).trace.re + b.2 = b.1.trace.re + b.2
  rw [embed_trace V isometry]

def embedMemory {e : ℕ} (V : RewindCircuit.Rect d e) (isometry : Vᴴ * V = 1)
    (s : Memory d) : Memory e where
  alive := s.alive
  state := ⟨V * s.state.density * Vᴴ, s.state.positive.mul_mul_conjTranspose_same V,
    (embed_trace V isometry _).trans s.state.normalized⟩

@[simp] theorem Blocks.embed_ofMemory {e : ℕ} (V : RewindCircuit.Rect d e) (isometry : Vᴴ * V = 1)
    (s : Memory d) : Blocks.embed V (Blocks.ofMemory s) = Blocks.ofMemory (embedMemory V isometry s) := by
  cases h : s.alive <;> simp [Blocks.embed, Blocks.ofMemory, embedMemory, h]

theorem flag_isometry (d : ℕ) {w : ℕ} (flag : Fin w) :
    (InstrumentDilation.zeroEmbedding d flag)ᴴ * InstrumentDilation.zeroEmbedding d flag = 1 := by
  ext i j : 1
  rw [Matrix.mul_apply, Finset.sum_eq_single (finProdFinEquiv (i,flag))]
  · simp [Matrix.conjTranspose_apply, InstrumentDilation.zeroEmbedding, Matrix.one_apply]
  · intro x _ ne
    simp [Matrix.conjTranspose_apply, InstrumentDilation.zeroEmbedding, ne]
  · simp

/-- A recorder's local unnormalized branch maps. Active histories retain
their exact weighted matrix. If a branch halts, its trace is sufficient. -/
structure Local (K : Kernel (Memory d) O padded) where
  failure : O
  continues : O → Bool
  failure_stops : continues failure = false
  active : Fin padded → O → Operator d →ₗ[ℝ] Operator d
  alive : ∀ s c o, (K.advance s c o).alive = continues o
  stopped : ∀ s c, s.alive = false → K.draw s c = PMF.pure failure
  mass : ∀ s c o, s.alive = true →
    (active c o s.state.density).trace.re = (K.draw s c o).toReal
  next : ∀ s c o, s.alive = true → continues o = true →
    active c o s.state.density = (K.draw s c o).toReal • (K.advance s c o).state.density

namespace Local

variable {K : Kernel (Memory d) O padded} (L : Local K)

/-- Keep halted mass only on the failure record. Its initial state and any
state change during an abort cannot affect that or a later record. -/
def transition (c : Fin padded) (o : O) : Blocks d →ₗ[ℝ] Blocks d :=
  let live := (L.active c o).comp (LinearMap.fst ℝ (Operator d) ℝ)
  if L.continues o then live.prod 0
  else (0 : Blocks d →ₗ[ℝ] Operator d).prod
    (traceReal.comp live + if o = L.failure then LinearMap.snd ℝ (Operator d) ℝ else 0)

theorem embed_transition {e : ℕ} {J : Kernel (Memory e) O padded} (M : Local J)
    (V : RewindCircuit.Rect d e) (isometry : Vᴴ * V = 1)
    (failure : L.failure = M.failure) (flags : L.continues = M.continues)
    (active : ∀ c o ρ, V * L.active c o ρ * Vᴴ = M.active c o (V * ρ * Vᴴ))
    (c : Fin padded) (o : O) (b : Blocks d) :
    Blocks.embed V (L.transition c o b) = M.transition c o (Blocks.embed V b) := by
  rcases b with ⟨ρ, w⟩
  cases flag : L.continues o
  · have other : M.continues o = false := by rw [← flags, flag]
    have act := active c o ρ
    have tr : (M.active c o (V * ρ * Vᴴ)).trace.re = (L.active c o ρ).trace.re := by
      rw [← act, embed_trace V isometry]
    by_cases h : o = L.failure
    · subst o
      simp [transition, flag, other, Blocks.embed, traceReal, ← failure, tr]
    · simp [transition, flag, other, Blocks.embed, traceReal, ← failure, h, tr]
  · have other : M.continues o = true := by rw [← flags, flag]
    simp [transition, flag, other, Blocks.embed, active]

theorem transition_weight (s : Memory d) (c : Fin padded) (o : O) :
    L.transition c o (Blocks.ofMemory s) =
      (K.draw s c o).toReal • Blocks.ofMemory (K.advance s c o) := by
  cases h : s.alive with
  | false =>
    rw [L.stopped s c h]
    by_cases ho : o = L.failure
    · subst o
      simp [transition, Blocks.ofMemory, h, L.alive, L.failure_stops, traceReal, PMF.pure_apply]
    · cases h' : L.continues o <;>
        simp [transition, Blocks.ofMemory, h, L.alive, h', traceReal, PMF.pure_apply, ho]
  | true =>
    cases h' : L.continues o with
    | false =>
      by_cases ho : o = L.failure
      · subst o
        simp [transition, Blocks.ofMemory, h, L.alive, L.failure_stops, traceReal, L.mass s c _ h]
      · simp [transition, Blocks.ofMemory, h, L.alive, h', traceReal, L.mass s c o h, ho]
    | true =>
      simp [transition, Blocks.ofMemory, h, L.alive, h', L.next s c o h h']

def path : (T : ℕ) → (Fin T → Fin padded) → (Fin T → O) → Blocks d →ₗ[ℝ] Blocks d
  | 0, _, _ => LinearMap.id
  | n+1, tape, out => (path n (Fin.tail tape) (Fin.tail out)).comp
      (L.transition (tape 0) (out 0))

end Local

theorem run_apply_succ {K : Kernel (Memory d) O padded} (s : Memory d)
    (n : ℕ) (tape : Fin (n+1) → Fin padded) (out : Fin (n+1) → O) :
    (K.run s (n+1) tape out).toReal = (K.draw s (tape 0) (out 0)).toReal *
      (K.run (K.advance s (tape 0) (out 0)) n (Fin.tail tape) (Fin.tail out)).toReal := by
  rw [Kernel.run, PMF.bind_apply, tsum_eq_single (out 0)]
  · rw [PMF.map_apply, tsum_eq_single (Fin.tail out)]
    · simp only [Fin.cons_self_tail, ite_true, ENNReal.toReal_mul]
    · intro x hx
      have different : out ≠ Fin.cons (out 0) x := by
        intro h
        exact hx (by simpa only [Fin.tail_cons] using (congrArg Fin.tail h).symm)
      simp only [different, ite_false]
  · intro x hx
    have zero : ((K.run (K.advance s (tape 0) x) n (Fin.tail tape)).map (Fin.cons x)) out = 0 := by
      rw [PMF.map_apply]
      have each (y : Fin n → O) : out ≠ Fin.cons x y := by
        intro h
        exact hx (by simpa only [Fin.cons_zero] using (congrFun h 0).symm)
      simp [each]
    rw [zero, mul_zero]

namespace Local

variable {K : Kernel (Memory d) O padded} (L : Local K)

theorem path_mass (s : Memory d) (T : ℕ) (tape : Fin T → Fin padded) (out : Fin T → O) :
    Blocks.mass (L.path T tape out (Blocks.ofMemory s)) = (K.run s T tape out).toReal := by
  induction T generalizing s with
  | zero =>
    have h : out = Fin.elim0 := Subsingleton.elim _ _
    simp [Local.path, Kernel.run, h, PMF.pure_apply]
  | succ n ih =>
    rw [Local.path, LinearMap.comp_apply, L.transition_weight, map_smul, map_smul, ih,
      run_apply_succ]
    rfl

include L in
/-- An initial classical mixture on the full active and halted blocks
has exactly the weighted trajectory law, including zero-weight branches. -/
theorem run_mixture {H : Type} [Fintype H] (μ : PMF H) (s : H → Memory d)
    (start : Memory d)
    (initial : Blocks.ofMemory start = ∑ h, (μ h).toReal • Blocks.ofMemory (s h))
    (T : ℕ) (tape : Fin T → Fin padded) :
    K.run start T tape = μ.bind fun h => K.run (s h) T tape := by
  ext out
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [← L.path_mass, initial, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun h _ => ENNReal.mul_ne_top (μ.apply_ne_top h)
      ((K.run (s h) T tape).apply_ne_top out))]
  simp only [map_sum, map_smul, ENNReal.toReal_mul, path_mass, smul_eq_mul]

/-- Agreement of the local linear actions on the embedded blocks suffices
for trajectory agreement. The embedding may retain a classical flag. -/
theorem run_agree {e : ℕ} {J : Kernel (Memory e) O padded} (M : Local J)
    (E : Blocks d →ₗ[ℝ] Blocks e) (s : Memory d) (t : Memory e)
    (initial : E (Blocks.ofMemory s) = Blocks.ofMemory t)
    (localAction : ∀ c o ρ, E (L.transition c o ρ) = M.transition c o (E ρ))
    (trace : ∀ ρ, Blocks.mass (E ρ) = Blocks.mass ρ)
    (T : ℕ) (tape : Fin T → Fin padded) : K.run s T tape = J.run t T tape := by
  have pathAction : ∀ (n : ℕ) (cs : Fin n → Fin padded) (os : Fin n → O) ρ,
      E (L.path n cs os ρ) = M.path n cs os (E ρ) := by
    intro n
    induction n with
    | zero => simp [Local.path]
    | succ n ih =>
      intro cs os ρ
      rw [Local.path, Local.path, LinearMap.comp_apply, LinearMap.comp_apply, ih, localAction]
  ext out
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [← L.path_mass, ← M.path_mass, ← initial, ← pathAction, trace]

end Local
end
end OwfCommit.RecorderLinearReplay
