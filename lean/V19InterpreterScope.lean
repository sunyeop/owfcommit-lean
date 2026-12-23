import V19UniformArgument

/-! The registered sender language and the operational adversaries are two
separate inputs. An operational encoding suffices to transfer binding. -/
namespace OwfCommit.V19InterpreterScope
open ClassicalInteraction NativeSenderOpening V19PublicKey
open scoped ENNReal
noncomputable section

/-- The circuit interface has no coverage or inhabitation requirement. -/
def empty : Interpreter where
  Program := Empty
  circuit _ p := Empty.elim p

theorem empty_binding (efficient : BitProtocol → Prop) (P : BitProtocol)
    (live : BitProtocol → ℕ → Transcript → Bool) :
    CollapseBinding (empty.semantics efficient live).execution P := by
  intro p
  exact Empty.elim p

section CHV

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)

/-- The typed hash premise quantifies over requests containing a program
in the same sender language. -/
def empty_hash (c : ℕ+) :
    V19NativePreparedCommitment.InterpreterTarget (I := I) (f := f)
      (M := V19FairTapeMachine.original V19UniformInverter.backend d) empty
      (V19SenderReflection.finiteFor I f empty) c := by
  unfold V19NativePreparedCommitment.InterpreterTarget
  apply V19UniformCollisionRegistration.ofBaseInversion
  intro request
  change V19UniformCollisionRegistration.Request empty at request
  exact Empty.elim request.sender

def empty_words
    (ideal : ∃ (cfg : V19CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
      V19CHVIdealBound.LowerBound (I := I) (f := f) cfg δ)
    (u : empty.Program) (sign : Bool) (k a : ℕ) :
    V19InverterWordCertificate.Certificate I f empty (V19SenderReflection.finiteFor I f empty)
      ideal u sign k a := Empty.elim u

end CHV

section NP

open ArgumentReduction ProverInstruments SimulatorCost

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}

/-- The word compiler must register a sender even at a single fixed
precision. The vacuous CHV and hash premises do not ensure this. -/
theorem empty_no_opening (D : WitnessPreservingReduction K R) (U : Family R)
    (gens : U.Program → ℕ → V19NPGenerator.Generator R)
    (lengths : ∀ A, ∃ C k : ℕ, ∀ n, (gens A n).width ≤ C * (n + 1) ^ k)
    (key : V19Grid.KeyWire F) (f : FunctionFamily d) (G : GateSet)
    (program : Nonempty U.Program) :
    ¬ Nonempty (V19GateOpening.FixedCompilation D U gens lengths empty key f G) := by
  rintro ⟨compiler⟩
  obtain ⟨p⟩ := program
  exact Empty.elim (compiler.program p 0)

end NP

/-- Use an independently specified operational interpreter as `S`.
A single registered program represents each of its programs at every
sufficiently large length, by an encoding of the actual instruments. -/
def Covers (S J : Interpreter) (P : BitProtocol) : Prop :=
  ∀ s : S.Program, ∃ j : J.Program, ∀ᶠ n in Filter.atTop,
    Nonempty (V19NativeSenderEncoding.Encoding (S.circuit P s n) (J.circuit P j n))

theorem empty_not_covers (S : Interpreter) (P : BitProtocol) (operational : Nonempty S.Program) :
    ¬ Covers S empty P := by
  intro covers
  obtain ⟨s⟩ := operational
  obtain ⟨j, _⟩ := covers s
  exact Empty.elim j

theorem binding_of_covers (S J : Interpreter) (P : BitProtocol)
    (efficient : BitProtocol → Prop) (live : BitProtocol → ℕ → Transcript → Bool)
    (covers : Covers S J P) (binding : CollapseBinding (J.semantics efficient live).execution P) :
    CollapseBinding (S.semantics efficient live).execution P := by
  intro s
  obtain ⟨j, encoded⟩ := covers s
  have negligible := negligible_iff_eventually_lt_inv_pow.mp (binding j)
  apply negligible_iff_eventually_lt_inv_pow.mpr
  intro k
  filter_upwards [encoded, negligible k] with n enc small
  obtain ⟨encoding⟩ := enc
  change ENNReal.ofReal |(test (S.circuit P s n) P n (live P n)).signedGap P n| < _
  rw [← encoding.gap P n (live P n)]
  exact small

theorem binding_of_compact_covers {H : ℕ → Type} (E : ∀ n, V19CompactOpening.Codec (H n))
    (S J : Interpreter) (P : BitProtocol) (efficient : BitProtocol → Prop)
    (live : BitProtocol → ℕ → Transcript → Bool) (covers : Covers S J P)
    (binding : V19CompactPrograms.Binding E P (V19CompactPrograms.compact E J) (live P)) :
    CollapseBinding (S.semantics efficient live).execution P :=
  binding_of_covers S J P efficient live covers
    ((V19CompactPrograms.binding_compact E P J efficient live).mp binding)

/-- Even with a singleton program type, an interpreter can give its sole
program an arbitrary mathematical family of circuits. -/
def singletonFamily (family : ℕ → Circuit) : Interpreter where
  Program := Unit
  circuit _ _ := family

@[simp] theorem singletonFamily_circuit (family : ℕ → Circuit) (P : BitProtocol) (n : ℕ) :
    (singletonFamily family).circuit P () n = family n := rfl

end
end OwfCommit.V19InterpreterScope
