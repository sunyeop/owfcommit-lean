import V19GaugeProofEstimate
import V19RootScheduledSetup

/-! Specialize the alternating tests to the sender used in the scheduled
root estimate, with its actual public sample count. -/
namespace OwfCommit.V19FreshProofEstimate

open ClassicalInteraction NativeSenderOpening V19PublicKey V19MotionProof V19GaugeProof
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open private OwfCommit.V19RootTerminalEstimate.dilation from V19RootTerminalEstimate

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n a : ℕ} {h : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool}
  (G : V19RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)
  (mode : V19CommonRootReadout.Mode I f G.circuit n)
  {D k t u s : ℕ}

abbrev gate := OwfCommit.V19RootTerminalEstimate.dilation I f G.circuit n h sign mode

abbrev samples := V19UniformEstimateCutoff.pairs (G.precision b)

local notation "T₀" => (gate G mode)
local notation "p₀" => (samples G b)

theorem estimate_root (e : Fin G.circuit.memory ↪ Fin D)
    (j : Fin (G.circuit.memory * (3*(T₀).workspace)) ↪ Fin D)
    (prep : Run Unit D k u) (P Q : Run Bool D k t) (reset : Run Unit D k s)
    (hp : Prepares e j (V19HeavySourceEstimate.Layout.J T₀) prep)
    (hP : Exact j P.plan t (testA T₀).instrument)
    (hQ : Exact j Q.plan t (testB T₀).instrument)
    (hr : Erases e j (V19RestoreProofChannel.channel (V19HeavySourceEstimate.Layout.J T₀)
      (V19HeavySourceEstimate.Layout.J_iso T₀)) reset) :
    Exact e (V19GaugeProof.estimate prep P Q reset p₀).plan (u + (scoredTicks t p₀ + s))
      (G.estimate b mode ()) :=
  estimate_exact T₀ e j prep P Q reset p₀ hp hP hQ hr

end
end OwfCommit.V19FreshProofEstimate
