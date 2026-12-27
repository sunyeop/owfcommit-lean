import OwfCommit.Extraction.PrefixCircuit.First
import OwfCommit.Recording.Construction.Choice
import OwfCommit.Extraction.ChoiceCircuit.Codec
import OwfCommit.Extraction.HonestSuffix.Code

/-!
# Reachable outputs of the extraction prefix

A successful output identifies an intermediate coordinate from the prefix and a continuation
that returns the final coordinate. The same decomposition combines the uniform
implementations of selection, prefix execution and continuation.
-/
namespace OwfCommit.PrefixCircuit
open ClassicalInteraction
open PublicHashKey (Index)
open StackProgramCode (Word)
open MeasuredProgramPlan (Plan)
open ResponseSamplerData (Serves)
open ResponseSamplerOption (encode)
open WordAlgorithmCalc WordAlgorithmJoin
open RecorderConstructionChoice (first setup work)
open RecorderConstructionPrefix (Start)
open OperationalPooledCHV CHVPrefixExecution
open ResponseSamplerLocal (bind)
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 2500
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

section Point
variable {n k a b D : ℕ} {sign : Bool} {h : (ProtocolGrid.schedule I.wire f).normal n = true}
    (T : Native I f n h sign a b)
    (U : Plan (Option (Pick T)) D k) (P : Plan (Option (Coord T)) D k)
    (s : ℕ) (B : RecorderConstructionChoice.Work T D k)

theorem first_eq : first T U P s B = composed U P s B := by
  unfold first composed
  apply congrArg (bind U 4)
  funext q
  cases q <;> rfl

theorem reaches {p : Pick T} {q : Coord T} (hist : List (Bits k))
    (out : (first T U P s B).output hist = some (p,q)) :
    ∃ z : Coord T, P.output ((hist.drop 4).take s) = some z ∧
      (B p z).output ((hist.drop 4).drop s) = some q := by
  change (setup T P s B (U.output (hist.take 4))).output (hist.drop 4) = some (p,q) at out
  cases e : U.output (hist.take 4) with
  | none =>
    rw [e] at out
    contradiction
  | some j =>
    rw [e] at out
    change ((work T B j (P.output ((hist.drop 4).take s))).output ((hist.drop 4).drop s)).map
      (Prod.mk j) = some (p,q) at out
    cases l : P.output ((hist.drop 4).take s) with
    | none =>
      rw [l] at out
      contradiction
    | some z =>
      rw [l] at out
      obtain ⟨v,e₀,eq⟩ := Option.map_eq_some_iff.mp out
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨z,rfl,e₀⟩

end Point

variable {Y : Type} {r n k a b D s t : Y → ℕ} {u : Y → Word} {sign : Y → Bool}
    {h : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true}
    {T : ∀ x, Native I f (n x) (h x) (sign x) (a x) (b x)}
    {U : ∀ x, Plan (Option (Pick (T x))) (D x) (k x)}
    {P : ∀ x, Plan (Option (Coord (T x))) (D x) (k x)}
    {B : ∀ x, RecorderConstructionChoice.Work (T x) (D x) (k x)}
    {code : ∀ x, Coord (T x) → Word}

theorem first_serves (input : Fits r u)
    (K : Computes r u (digits k)) (S : Computes r u (digits s))
    (picker : Serves r u U (fun _ => 4) (fun _ => encode ChoiceCircuitCodec.save))
    (run : Serves r u P s (fun x => encode (code x)))
    (W : Work r u B t (fun _ => ChoiceCircuitCodec.save) code) :
    Serves r u (fun x => first (T x) (U x) (P x) (s x) (B x))
      (fun x => 4+(s x+t x))
      (fun x => encode (saved ChoiceCircuitCodec.save (code x))) := by
  simp only [first_eq]
  exact composed_serves input K S picker run W

end
end OwfCommit.PrefixCircuit
