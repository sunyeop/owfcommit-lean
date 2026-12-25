import V19SelectorWidthCode

/-! A fair tape of polynomially bounded logical length can be supplied as
the prefix of a computable polynomial length tape. Only the full tape length
is used by the machine. Splitting the tape below is a probability identity.
In particular the continuation gets every sampled bit, including the suffix. -/
namespace OwfCommit.V19PaddedFairTape

open V19FairTapeMachine V19PooledInverterSynthesis TwoPhaseCommitment

open private OwfCommit.V19SelectorWidthCode.Bounded
  OwfCommit.V19SelectorWidthCode.input OwfCommit.V19SelectorWidthCode.literal
  OwfCommit.V19SelectorWidthCode.add OwfCommit.V19SelectorWidthCode.mul from V19SelectorWidthCode

private def power : ℕ → WidthProgram
  | 0 => .literal 1
  | k+1 => .mul (power k) (.add .input (.literal 1))

private theorem power_value (n k : ℕ) : ((power k).execute n).1 = (n+1)^k := by
  induction k with
  | zero => simp [power, WidthProgram.execute]
  | succ k ih => simp only [power, WidthProgram.execute, ih, pow_succ]

private theorem power_bounded (k : ℕ) : OwfCommit.V19SelectorWidthCode.Bounded (power k) := by
  induction k with
  | zero => exact OwfCommit.V19SelectorWidthCode.literal 1
  | succ k ih =>
    exact OwfCommit.V19SelectorWidthCode.mul ih
      (OwfCommit.V19SelectorWidthCode.add OwfCommit.V19SelectorWidthCode.input (OwfCommit.V19SelectorWidthCode.literal 1))

def cap (c k n : ℕ) := c*(n+1)^k

def controller (c k : ℕ) : WidthCode (cap c k) where
  program := .mul (.literal c) (power k)
  result n := by simp only [WidthProgram.execute, power_value, cap]
  polynomial := (OwfCommit.V19SelectorWidthCode.mul (OwfCommit.V19SelectorWidthCode.literal c) (power_bounded k)).2

theorem cap_poly (c k : ℕ) : Polynomial (cap c k) := ⟨c,k,fun _ => le_rfl⟩

structure Cover (w : ℕ → ℕ) where
  c : ℕ
  k : ℕ
  fits : ∀ n, w n ≤ cap c k n

theorem cover_iff {w : ℕ → ℕ} : Nonempty (Cover w) ↔ Polynomial w := by
  constructor
  · rintro ⟨C⟩
    exact ⟨C.c,C.k,C.fits⟩
  · rintro ⟨c,k,h⟩
    exact ⟨⟨c,k,h⟩⟩

def split {a b : ℕ} (h : a ≤ b) : Bits b ≃ Bits a × Bits (b-a) :=
  (Equiv.cast (congrArg Bits (Nat.add_sub_of_le h).symm)).trans (splitTape a (b-a))

noncomputable section

/-- The law holds for any continuation, even one which reads all spare bits. -/
theorem bind_split {a b : ℕ} (h : a ≤ b) {X : Type} (K : Bits b → PMF X) :
    (PMF.uniformOfFintype (Bits b)).bind K =
      (PMF.uniformOfFintype (Bits a)).bind fun used =>
        (PMF.uniformOfFintype (Bits (b-a))).bind fun spare =>
          K ((split h).symm (used,spare)) := by
  rw [← PermutationDecoder.map_uniform (split h).symm, NativeTape.Reader.uniform_pair]
  simp only [PMF.bind_map, PMF.bind_bind, Function.comp_def]

variable {B : Backend} {d w : ℕ → ℕ}

abbrev Cover.size (C : Cover w) := cap C.c C.k

def sample (hd : Polynomial d) (C : Cover w) (q : Code B (fun n => d n + C.size n)) :
    Code B d :=
  .fair hd (cap_poly C.c C.k) (controller C.c C.k) q

/-- Conditional law with the first logical bits fixed. This is used only
to compute expectations of the physical program in `sample`. -/
def conditional (C : Cover w) (q : Code B (fun n => d n + C.size n))
    (n : ℕ) (y : Bits (d n)) (used : Bits (w n)) : PMF (Option (Bits n)) :=
  (PMF.uniformOfFintype (Bits (C.size n - w n))).bind fun spare =>
    q.run n (append y ((split (C.fits n)).symm (used,spare)))

theorem run_sample (hd : Polynomial d) (C : Cover w)
    (q : Code B (fun n => d n + C.size n)) (n : ℕ) (y : Bits (d n)) :
    (sample hd C q).run n y =
      (PMF.uniformOfFintype (Bits (w n))).bind (conditional C q n y) := by
  rw [sample, Code.run_fair]
  exact bind_split (C.fits n) (fun tape => q.run n (append y tape))

/-- The explicit-input interface represents conditional laws. Its only
physical execution in the security proof is the original machine below. -/
def conditioned (B : Backend) (d w : ℕ → ℕ) : ComputationModel (fun n => d n + w n) where
  ClassicalP := B.Classical (fun n => d n + w n)
  eval := B.eval
  UniformQPT := Σ C : Cover w, Code B (fun n => d n + C.size n)
  run program n x :=
    let parts := splitTape (d n) (w n) x
    conditional program.1 program.2 n parts.1 parts.2

theorem conditioned_run (C : Cover w) (q : Code B (fun n => d n + C.size n))
    (n : ℕ) (y : Bits (d n)) (used : Bits (w n)) :
    (conditioned B d w).run ⟨C,q⟩ n ((splitTape (d n) (w n)).symm (y,used)) =
      conditional C q n y used := by
  simp only [conditioned, Equiv.apply_symm_apply]

/-- This construction requires no instruction for computing the logical width.
The program that is submitted to the OWF game samples the full physical tape. -/
def fair (hd : Polynomial d) : FairInput (original B d) (conditioned B d) where
  sample _ _ p := sample hd p.1 p.2
  run_sample w _ p n y := by
    obtain ⟨C,q⟩ := p
    exact (run_sample hd C q n y).trans (congrArg (PMF.bind _) (funext fun t =>
      (conditioned_run C q n y t).symm))

theorem oneWay_sample {f : FunctionFamily d} (hf : IsPostQuantumOWF (original B d) f)
    (C : Cover w) (q : Code B (fun n => d n + C.size n)) :
    Negligible (inversionProbability f (fun n y =>
      (PMF.uniformOfFintype (Bits (w n))).bind (conditional C q n y))) := by
  have execution : (original B d).run (sample hf.outputLength C q) =
      fun n y => (PMF.uniformOfFintype (Bits (w n))).bind (conditional C q n y) :=
    funext fun n => funext fun y => run_sample hf.outputLength C q n y
  rw [← execution]
  exact hf.oneWay _

theorem selector_cover {F : NativeTargetHash.Family} (I : V19PublicKey.Index F)
    (f : FunctionFamily d) (hash : Polynomial F.input) :
    Nonempty (Cover (width I f)) :=
  cover_iff.mpr (width_polynomial I f hash)

end
end OwfCommit.V19PaddedFairTape
