import OwfCommit.Model.SemanticUniformity
import OwfCommit.Hashing.PublicHashKey

/-! The abstract target-collision game does not certify evaluation of the
hash bytes. A fixed-length output recoding preserves the game exactly, even
when the recoding has no evaluator. -/
namespace OwfCommit.AdaptiveCompilerScope
namespace Hash

open NativeTargetHash PublicHashKey UniformWordMachine Filter
open scoped Classical ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def masked (F : Family) (mask : ∀ n, Bits (F.output n)) : Family :=
  { F with hash := fun n key x i => xor (F.hash n key x i) (mask n i) }

def maskedIndex {F : Family} (I : Index F) (mask : ∀ n, Bits (F.output n)) : Index (masked F mask) :=
  ⟨I.length,I.index,I.uniform⟩

theorem masked_collision_iff (F : Family) (mask : ∀ n, Bits (F.output n)) (n : ℕ)
    (key : F.Key n) (x y : Bits (F.input n)) :
    (masked F mask).hash n key x = (masked F mask).hash n key y ↔ F.hash n key x = F.hash n key y := by
  constructor
  · intro equal
    funext i
    have atBit := congrFun equal i
    change xor (F.hash n key x i) (mask n i) = xor (F.hash n key y i) (mask n i) at atBit
    have undo (x b : Bool) : xor (xor x b) b = x := by cases x <;> cases b <;> rfl
    simpa only [undo] using congrArg (fun b => xor b (mask n i)) atBit
  · rintro equal
    exact congrArg (fun result : Bits (F.output n) => fun i => xor (result i) (mask n i)) equal

open private OwfCommit.NativeTargetHash.Family.baseCheck from OwfCommit.Hashing.NativeTargetHash

theorem masked_baseExperiment (F : Family) (mask : ∀ n, Bits (F.output n)) (n : ℕ)
    (start : PMF (Bits (F.input n)))
    (finish : F.Key n → Bits (F.input n) → PMF (Option (Bits (F.input n)))) :
    (masked F mask).baseExperiment n start finish = F.baseExperiment n start finish := by
  have check (key : F.Key n) (target : Bits (F.input n)) :
      OwfCommit.NativeTargetHash.Family.baseCheck (masked F mask) n key target =
        OwfCommit.NativeTargetHash.Family.baseCheck F n key target := by
    funext candidate
    cases candidate with
    | none => rfl
    | some alternative =>
      simp only [OwfCommit.NativeTargetHash.Family.baseCheck,masked_collision_iff]
  unfold Family.baseExperiment
  rw [show (masked F mask).keygen n = F.keygen n from rfl]
  simp only [check]
  rfl

/-- Equality of hash outputs is the only use of the output bytes by the
base target game. The same reduction remains valid after XOR recoding. -/
def masked_reduction {d : ℕ → ℕ} {M : ComputationModel d} {f : FunctionFamily d}
    {F : Family} (R : ClassicalTargetReduction F M f) (mask : ∀ n, Bits (F.output n)) :
    ClassicalTargetReduction (masked F mask) M f where
  Attack := R.Attack
  first := R.first
  second := R.second
  simulate := R.simulate
  simulate_first := R.simulate_first
  simulate_second := R.simulate_second
  invert A k high := R.invert A k (high.mono fun n reached =>
    (masked_baseExperiment F mask n (R.first A n) (R.second A n)) ▸ reached)

def input {F : Family} (I : Index F) (n : ℕ) (key : Bits (I.length n)) (x : Bits (F.input n)) :
    Message := GateStream.unary n ++ List.ofFn key ++ List.ofFn x

/-- The deterministic oracle used by a wire implementation must compute
the hash bytes on the actual public key encoding and input. -/
def Evaluator {F : Family} (I : Index F) : Prop :=
  ∃ machine : Machine, ∀ n (key : Bits (I.length n)) (x : Bits (F.input n)),
    ∃ out, machine.run n (input I n key x) = some out ∧
      out.output = List.ofFn (F.hash n (I.index n key) x)

/-- For positive output lengths, some collision-preserving recoding has
no evaluator even on the one all-zero wire key and input at each length. -/
private theorem diagonal_labels (query : ℕ → Message) (width : ℕ → ℕ)
    (positive : ∀ᶠ n in atTop, 0 < width n) :
    ∃ target : ℕ → Bool, ∀ machine : Machine,
      ¬ ∀ᶠ n in atTop, ∃ out, machine.run n (query n) = some out ∧
        out.output = List.replicate (width n) (target n) := by
  let _ := SemanticUniformity.machine_countable
  have inhab : Nonempty Machine := ⟨copyMachine⟩
  let predict (M : Machine) (n : ℕ) : ℝ := SemanticUniformity.value
    (decide ((M.run n (query n)).map Result.output = some (List.replicate (width n) true)))
  obtain ⟨target,miss⟩ := SemanticUniformity.diagonal predict
  refine ⟨target,fun machine code => ?_⟩
  have impossible : ∃ᶠ n in atTop, False := ((miss machine).and_eventually (positive.and code)).mono fun n ⟨apart,pos,existsRun⟩ => by
    obtain ⟨r,ran,out⟩ := existsRun
    have same : predict machine n = SemanticUniformity.value (target n) := by
      dsimp only [predict]
      rw [ran,Option.map_some,out]
      cases target n with
      | true => simp
      | false =>
        have unequal : List.replicate (width n) false ≠ List.replicate (width n) true := by
          obtain ⟨_,eq⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
          rw [eq,List.replicate_succ,List.replicate_succ]
          simp
        simp only [Option.some.injEq,unequal,decide_false]
    rw [same,sub_self,abs_zero] at apart
    linarith
  simp at impossible

private def probeMask {F : Family} (I : Index F) (target : ℕ → Bool) (n : ℕ) (i : Fin (F.output n)) : Bool :=
  xor (F.hash n (I.index n (fun _ => false)) (fun _ => false) i) (target n)

private theorem probe_masked {F : Family} (I : Index F) (target : ℕ → Bool) (n : ℕ) :
    (masked F (probeMask I target)).hash n (I.index n (fun _ => false)) (fun _ => false) = fun _ => target n := by
  funext i
  simp only [masked,probeMask]
  cases F.hash n (I.index n (fun _ => false)) (fun _ => false) i <;> cases target n <;> rfl

theorem exists_mask_without_evaluator {F : Family} (I : Index F) (positive : ∀ n, 0 < F.output n) :
    ∃ mask : ∀ n, Bits (F.output n), ¬ Evaluator (maskedIndex I mask) := by
  obtain ⟨target,miss⟩ := diagonal_labels (fun n => input I n (fun _ => false) (fun _ => false))
    F.output (Eventually.of_forall positive)
  refine ⟨probeMask I target,?_⟩
  rintro ⟨machine,code⟩
  refine miss machine (Eventually.of_forall fun n => ?_)
  obtain ⟨r,ran,out⟩ := code n (fun _ => false) (fun _ => false)
  refine ⟨r,ran,?_⟩
  change r.output = List.ofFn ((masked F (probeMask I target)).hash n (I.index n (fun _ => false)) (fun _ => false)) at out
  rw [probe_masked,List.ofFn_const] at out
  exact out

/-- A machine for the shifted and packed hash bytes used by the public
protocol. This is the operation called by the chronological sender. -/
def WireEvaluator {F : Family} (I : Index F) : Prop :=
  ∃ machine : Machine, ∀ n (key : Bits (I.wire.width n)) (x : Bits (F.width n)),
    ∃ out, machine.run n (GateStream.unary n ++ List.ofFn key ++ List.ofFn x) = some out ∧
      out.output = I.wire.target n (List.ofFn key) (List.ofFn x)

private def probeKey {F : Family} (I : Index F) (n : ℕ) : Bits (I.wire.width n) :=
  I.send n (I.index n (fun _ => false),(fun _ => false))

private theorem probe_wire {F : Family} (I : Index F) (target : ℕ → Bool) (n : ℕ) :
    (maskedIndex I (probeMask I target)).wire.target n (List.ofFn (probeKey I n))
        (List.ofFn (fun _ : Fin (F.width n) => false)) = List.replicate (F.outputWidth n) (target n) := by
  let I' := maskedIndex I (probeMask I target)
  let F' := masked F (probeMask I target)
  change I'.wire.target n (List.ofFn (probeKey I' n))
      (List.ofFn (fun _ : Fin (F'.width n) => false)) = _
  rw [ProtocolGrid.KeyWire.target_native,probeKey,Index.read_send,Family.shiftedHash]
  change List.ofFn (pack fun _ : Fin (F.copies n) =>
    F'.hash n (I.index n (fun _ => false)) (fun _ => false)) = _
  rw [show F'.hash n (I.index n (fun _ => false)) (fun _ => false) = (fun _ => target n) from probe_masked I target n]
  change List.ofFn (fun _ : Fin (F.outputWidth n) => target n) = _
  exact List.ofFn_const _ _

/-- The base target reduction survives even when the exact public shifted
hash operation has no finite evaluator on legal wire inputs. -/
theorem nonuniform_wire_with_base_reduction {d : ℕ → ℕ} {M : ComputationModel d} {f : FunctionFamily d}
    {F : Family} (I : Index F) (R : ClassicalTargetReduction F M f) (positive : ∀ n, 0 < F.output n) :
    ∃ mask : ∀ n, Bits (F.output n),
      Nonempty (ClassicalTargetReduction (masked F mask) M f) ∧ ¬ WireEvaluator (maskedIndex I mask) := by
  let query (n : ℕ) := GateStream.unary n ++ List.ofFn (probeKey I n) ++
    List.ofFn (fun _ : Fin (F.width n) => false)
  have nonempty : ∀ᶠ n in atTop, 0 < F.outputWidth n :=
    (eventually_gt_atTop (0 : ℕ)).mono fun n hn =>
      Nat.mul_pos (ShiftedTargetHash.compressionCopies_pos hn (F.compresses n)) (positive n)
  obtain ⟨target,miss⟩ := diagonal_labels query F.outputWidth nonempty
  refine ⟨probeMask I target,⟨masked_reduction R _⟩,?_⟩
  rintro ⟨machine,code⟩
  refine miss machine (Eventually.of_forall fun n => ?_)
  let I' := maskedIndex I (probeMask I target)
  obtain ⟨r,ran,out⟩ := code n (probeKey I' n) (fun _ => false)
  exact ⟨r,ran,out.trans (probe_wire I target n)⟩

/-- Neither the base reduction nor the public polynomial width bounds imply
machine evaluation for the indexed family. The same inversion model and
one-way function are used across the witness. -/
theorem nonuniform_with_base_reduction {d : ℕ → ℕ} {M : ComputationModel d} {f : FunctionFamily d}
    {F : Family} (I : Index F) (R : ClassicalTargetReduction F M f) (positive : ∀ n, 0 < F.output n) :
    ∃ mask : ∀ n, Bits (F.output n),
      Nonempty (ClassicalTargetReduction (masked F mask) M f) ∧ ¬ Evaluator (maskedIndex I mask) := by
  obtain ⟨mask,miss⟩ := exists_mask_without_evaluator I positive
  exact ⟨mask,⟨masked_reduction R mask⟩,miss⟩

end
end Hash
end OwfCommit.AdaptiveCompilerScope
