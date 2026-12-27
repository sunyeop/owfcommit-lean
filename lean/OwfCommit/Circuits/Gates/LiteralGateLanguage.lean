import OwfCommit.Circuits.Gates.CanonicalGateStream
import OwfCommit.Circuits.AdaptiveControl.AdaptiveInstructionLayerDictionary

/-! Literal labels for validating the complete three-word block at the
width declared by the sender. A path must consume the entire machine
output, including the two phase lists, before its forward list can run. -/
namespace OwfCommit.LiteralGateLanguage

open ClassicalInteraction SimulatorCost FiniteGateSet GateStream
open AdaptiveInstructionLayerDictionary (instructions instructions_complete)

structure Edge (S : Type) where
  source : S
  target : S
  label : Message

inductive Path {S : Type} (edges : List (Edge S)) : S → S → Message → Prop
  | nil (v) : Path edges v v []
  | cons {e : Edge S} {v : S} {rest : Message} : e ∈ edges → Path edges e.target v rest →
      Path edges e.source v (e.label ++ rest)

theorem Path.append {S : Type} {edges : List (Edge S)} {v w z : S} {a b : Message}
    (first : Path edges v w a) (second : Path edges w z b) : Path edges v z (a++b) := by
  induction first with
  | nil => simpa using second
  | cons inside _ ih => simpa only [List.append_assoc] using Path.cons inside (ih second)

end OwfCommit.LiteralGateLanguage
