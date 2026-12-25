import V19WireProofLayout
import V19DrawProofInitShape
import V19PhaseProofAssemble

/-! Concatenate the physical preparation and schedule. Both parts are
emitted in the same qubit order and preserve the same private subspace. -/
namespace OwfCommit.V19PathProofLayoutCode

open V19CoherentProofShape (Setup physical workspace)
open V19UniformWordMachine (Machine)
open V19DecodeProofWalk (Steps)
open V19DrawProofInitShape (prepare)
open V19WireProofLayout (body)
open V19PhysicalGateSupport (stepBlockCheck)
open V19RoutineProofCalc V19RoutineProofJoin
open V19RoutineProofList (concatenate)
open V19StackProofCode (Word)
open V19DecodeProofField (unary)
open V19DecodeProofList (Commands code)
open V19CircuitProofPacket (cat)
open V19GateStream (rawStep encodeWord)

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

def forward (B : Setup) (M : Machine) : Steps (physical B M) :=
  prepare B M ++ body B M

theorem checked {d : ℕ} (B : Setup) (M : Machine) (dim : 2^B.p = d) :
    (forward B M).all (stepBlockCheck (d * 2^workspace B M)) = true := by
  rw [forward,List.all_append,V19DrawProofInitShape.blockCheck B M dim,
    V19WireProofLayout.blockCheck_dim B M dim]
  rfl

def packet (B : Setup) (M : Machine) : Word :=
  V19PhaseProofStream.inputWord B.p (workspace B M) (encodeWord ((forward B M).map rawStep))

variable {X : Type} {r : X → ℕ} {u : X → Word}
    (B : X → Setup) (M : Machine) (input : Fits r u)
    (P : Computes r u (digits fun x => (B x).p))
    (K : Computes r u (digits fun x => (B x).k))
    (T : Computes r u (digits fun x => (B x).t))
    (C : Computes r u (digits fun x => (B x).c))
    (H : Computes r u (fun x => (B x).header))

include input P K T C H

theorem commands :
    Commands r u (fun x => (forward (B x) M).map rawStep) := by
  have Q := V19WireProofLayout.physical_digits B M input P K T C H
  have first := V19DrawProofInitShape.commands M (S := B) input Q P T H C
  have rest := V19WireProofLayout.commands B M input P K T C H
  simp only [forward,List.map_append]
  exact concatenate input first rest

theorem emit : Computes r u (fun x => packet (B x) M) := by
  have W := V19WireProofLayout.workspace_digits B M input P K T C H
  exact cat input (cat input (unary input P) (unary input W))
    (code input (commands B M input P K T C H))

end
end OwfCommit.V19PathProofLayoutCode
