import OwfCommit.Recording.SourceCircuit.Phase

/-! Decide whether a second-branch terminal row can be formed from a stopped
sender position. This only reads the selected public header. -/
namespace OwfCommit.SourceCircuit

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmSlice
open WordAlgorithmRelease (literal)
open WordAlgorithmPredicate
open WordAlgorithmHistory (History)
open HonestImplementationCases (Some defaultCase)
open HonestImplementationSlots (slot)
open FairTapeMachine (WidthCode)
open PublicHashKey IndexedWireHash
open HonestOpening TwoPhaseCommitment CopySetup NativeSenderOpening SecondReadout
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2200
attribute [local irreducible] ProtocolGrid.schedule

variable {X : Type} {r n : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

local notation "A" => ProtocolGrid.schedule I.wire f
local notation "M" => (A).copies

variable (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d)

private theorem parsed {B : Schedule} {R : PublicStop.Rule} {S : Circuit} {m : ℕ}
    {j : Fin (B.copies.count m)} (p : Position S (R.protocol B.copies.protocol) m)
    (normal : B.normal m = true) :
    (SecondReadout.parse B R S m j p).isSome =
      let wire := B.copies.readCopy m p.transcript j
      ((B.setup m).parseHeader (r₁ := B.firstRounds m) wire).any fun h =>
        h.second := by
  simp only [SecondReadout.parse,dite_eq_left normal]
  split
  · rename_i hh
    rw [hh]; rfl
  · rename_i h hh
    conv_rhs => rw [hh]
    split
    · rename_i second
      conv_rhs => simp only [Option.any,second]
      rfl
    · rename_i other
      conv_rhs => simp only [Option.any,Bool.eq_false_iff.mpr other]
      rfl

theorem parse_transcript {B : Schedule} {R : PublicStop.Rule} {S : Circuit} {m : ℕ}
    {j : Fin (B.copies.count m)} {p : Position S (R.protocol B.copies.protocol) m}
    {D : Row B R m j (localTest S (R.protocol B.copies.protocol) m p)}
    (eq : SecondReadout.parse B R S m j p = some D) :
    D.transcript = p.transcript := by
  unfold SecondReadout.parse at eq
  split at eq
  · split at eq
    · contradiction
    · split at eq
      · cases eq; rfl
      · contradiction
  · contradiction

variable {R : PublicStop.Rule} {i : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x))}
    {S : X → Circuit} (p : ∀ x, Position (S x) (R.protocol (ProtocolGrid.schedule I.wire f).copies.protocol) (n x))

include hf C W in
theorem parseFlag (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val))
    (T : History r u (fun x => (p x).transcript)) :
    Some r u (fun x => SecondReadout.parse A R (S x) (n x) (i x) (p x)) := by
  apply branch input (HonestImplementationPrimitives.gate input N)
  · let q := Subtype.val (p := fun x => ThresholdParameters.output (n x) 0 < n x)
    have h := Poly.restrict input q
    have cal := HonestImplementationPrograms.build f C W h (N.restrict q)
    have G := slot hf C W (j := fun y => i (q y)) h (N.restrict q)
      (fun y => y.property) (J.restrict q)
    have L := HonestImplementationSlots.history M (j := fun y => i (q y)) h
      (T.restrict q) cal.span (J.restrict q)
    have normal := fun y => (ProtocolGrid.normal_iff I.wire f (n (q y))).mpr y.property
    apply defaultCase h (HonestImplementationHeaders.parse h G.widths L) (literal h [false])
    · intro y e
      dsimp only
      rw [parsed _ (normal y)]
      dsimp only
      rw [e]
      rfl
    · intro Y a head ok
      have H := Poly.restrict h a
      have U := HonestImplementationHeaders.unpack H (G.sub a).widths (L.restrict a) ok
      apply U.phase.output
      intro y
      dsimp only
      rw [parsed _ (normal (a y))]
      dsimp only
      rw [ok y]
      rfl
  · let q := Subtype.val (p := fun x => ¬ ThresholdParameters.output (n x) 0 < n x)
    apply (literal (Poly.restrict input q) [false]).output
    intro y
    have h : ¬ (A).normal (n (q y)) = true := fun e =>
      y.property ((ProtocolGrid.normal_iff I.wire f _).mp e)
    dsimp only
    rw [SecondReadout.parse,dite_eq_right h]
    rfl

end
end OwfCommit.SourceCircuit
