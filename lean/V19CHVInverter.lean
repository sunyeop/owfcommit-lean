import V19CHVControlledRead
import V19UniformInverterCost

/-! Attach the controlled terminal gate to the actual challenge-to-target
controller and the public binary copy selector. Both endpoint choices act
on the quantum output of the same prepared CHV prefix. -/
namespace OwfCommit.V19CHVInverter

open NativeSourceInversion V19PublicKey V19CHVControlledRead V19OperationalPooledCHV
open scoped Classical ENNReal
noncomputable section

section Target

variable {n d m range : ℕ} (cut : Fin m → Fin n) (law : PMF (Fin m)) (f : Bits n → Bits d)
  (fp : Fingerprints d range) (reader : V19SourceExtraction.Readout cut law f fp)
private abbrev native := V19SourceExtraction.family cut law f fp reader

/-- Execute the controlled gate and retain just the preimage coordinate.
An abort may come from the prefix, the failed validity check, or the
second endpoint. -/
def target (v : (native cut law f fp reader).Context)
    (prepared : Prepared (reader v).measured) : PMF (Option (Bits n)) :=
  V19CHVTerminalRead.proceed (run (reader v).measured prepared.state) (fun p => PMF.pure (some p.1))

theorem target_law (v : (native cut law f fp reader).Context) (prepared : Prepared (reader v).measured) :
    target cut law f fp reader v prepared = (native cut law f fp reader).extract v := by
  rw [target,run_eq _ prepared]
  exact V19CHVTerminalRead.preimage_law (reader v)

def challenge (prepare : ∀ v, Prepared (reader v).measured) (y : Bits d) : PMF (Option (Bits n)) :=
  V19UniformInverterCost.challenge cut law (fun i s a => target cut law f fp reader ⟨i,s,a⟩ (prepare _)) y

theorem challenge_law (prepare : ∀ v, Prepared (reader v).measured) (y : Bits d) :
    challenge cut law f fp reader prepare y = (native cut law f fp reader).transfer.inverterLaw y := by
  unfold challenge
  simp only [target_law]
  exact V19UniformInverterCost.challenge_family_eq cut law f fp reader y

end Target

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {sign : Bool} {k : ℕ} {b : ℕ → ℕ} {C : ℕ → ℕ+} (X : Family I f sign k b C)
private abbrev grid := V19Grid.schedule I.wire f
private abbrev Component (n : ℕ) := Fin ((grid (I := I) (f := f)).componentsPred n+1)
private abbrev Rep (n : ℕ) := Fin ((grid (I := I) (f := f)).repetitionsPred n+1)

open private OwfCommit.V19OperationalPooledCHV.contextCut from V19OperationalPooledCHV

/-- The quantum states at the exit of the selected native CHV prefixes.
The size and uniform synthesis of these prefixes are machine obligations. -/
abbrev Prefix := ∀ n normal (c : Component (I := I) (f := f) n) (j : Rep (I := I) (f := f) n)
    (v : (X.endpoint n normal c j).decoded.Context), Prepared ((X.endpoint n normal c j).readout v).measured

def copy (prepare : Prefix X) (n : ℕ) (c : Component (I := I) (f := f) n) (j : Rep (I := I) (f := f) n)
    (y : Bits (d n)) : PMF (Option (Bits n)) :=
  if normal : (grid (I := I) (f := f)).normal n = true then
    let E := X.endpoint n normal c j
    challenge (OwfCommit.V19OperationalPooledCHV.contextCut (normal := normal) c j) E.context (f n)
      (V19SourceExtraction.fingerprints (d n) (b n)) E.readout (prepare n normal c j) y
  else PMF.pure none

private theorem copy_eq (prepare : Prefix X) (n : ℕ) (c : Component (I := I) (f := f) n)
    (j : Rep (I := I) (f := f) n) (y : Bits (d n)) : copy X prepare n c j y = X.read n c j y := by
  by_cases h : (grid (I := I) (f := f)).normal n = true
  · simp only [copy,Family.read,h,dite_true]
    apply challenge_law
  · simp [copy,Family.read,h,grid]

open private OwfCommit.V19UniformInverterCost.decode from V19UniformInverterCost

/-- The outer program flips two fixed-width fair tapes. Padding aborts,
and a valid position hashes the original image once and executes its CHV
prefix followed by the controlled terminal isometry. -/
def inverter (prepare : Prefix X) : InverterLaw d := fun n y =>
  (PMF.uniformOfFintype (Bits (Nat.clog 2 ((grid (I := I) (f := f)).componentsPred n+1)))).bind fun i =>
    (OwfCommit.V19UniformInverterCost.decode i).elim (PMF.pure none) fun c =>
      (PMF.uniformOfFintype (Bits (Nat.clog 2 ((grid (I := I) (f := f)).repetitionsPred n+1)))).bind fun u =>
        (OwfCommit.V19UniformInverterCost.decode u).elim (PMF.pure none) fun j => copy X prepare n c j y

theorem inverter_law (prepare : Prefix X) : inverter X prepare = X.pooled := by
  funext n y
  rw [Family.pooled,V19UniformInverterCost.pooled_from_bits]
  simp only [inverter,copy_eq]

/-- One implementation of the gate controller at all lengths can be used
directly against the original OWF game. -/
theorem inversion_lower (prepare : Prefix X) (n : ℕ) (normal : (grid (I := I) (f := f)).normal n = true) :
    (V19OrderedPublic.forcedAverage I f n (X.length n normal).recorder.pair /
      (V19OrderedPublic.repetitionCount I f n : ℝ))^2 / V19HeavyPooledCHV.denominator (d := d) n (C n) -
      V19HeavyPooledCHV.fingerprintLoss (b n) ≤ (inversionProbability f (inverter X prepare) n).toReal := by
  rw [inverter_law]
  exact X.lower n normal

/-- Install the finite gate semantics in the public reduction. The machine
supplies a uniform implementation of this controller and the physical CHV
prefixes, while its equality with the security experiment is proved here. -/
def programs {exponent : ℕ} {M : ComputationModel d} {B : SenderSemantics} (a : B.Attack)
    (X : Family I f sign k (fun n => V19HeavyPooledBudget.bits (d := d) n exponent (C n)) C)
    (prepare : Prefix X) (machine : M.UniformQPT) (realizes : M.run machine = inverter X prepare)
    (collision : F.Attack)
    (localRuns : ∀ᶠ n in Filter.atTop, ∀ normal, Nonempty (V19NativeAssembly.Run I f a collision (X.length n normal))) :
    V19NativeAssembly.Programs I f (M := M) a sign k exponent C where
  family := X
  inverter := machine
  inverts := realizes.trans (inverter_law X prepare)
  collision := collision
  runs := localRuns

end
end OwfCommit.V19CHVInverter
