import OwfCommit.Circuits.Printing.Publish
import OwfCommit.Circuits.Printing.BoxPort

/-!
# Observations preserved by a row embedding

The measured index spaces may have different sizes. The private
register and any reference register are compared without a change of
basis, including on branches of probability zero.
-/
namespace OwfCommit.PrintedCircuit.Static.Window

open AdaptiveSender (Input input limit)
open CircuitModel (machine Interface)
open SharedOpeningProgram (Hardware)
open FreshAncilla (Simple generated_iff)
open CircuitStandard (Width width_iff)
open CircuitInverter (sized_iff)
open WordAlgorithmCalc (Computes)
open WordAlgorithmJoin (digits)
open FiniteGateSet (basis)
open CircuitDefer (blank)
open ClassicalInteraction ProverInstruments
open FreshAncilla (action)
open CircuitFreshSender (binary discard)
open CircuitContinuation (Equivalent)
open CompiledViews (withReference)
open NativeSenderOpening (readEffect)
open SharedOpening (decodeReport)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

namespace Aligned

variable {q : ℕ} {S T : Simple q} {u : Bits S.work → Message} {v : Bits T.work → Message}
  (H : Aligned S T u v)

include H

theorem run (ρ : State (2^q)) :
    (action S.body S.valid (decodeReport ∘ u)).run ρ =
      (action T.body T.valid (decodeReport ∘ v)).run ρ := by
  obtain ⟨e,h,a⟩ := H
  exact h.run_eq _ _ (fun i => congrArg decodeReport (a i).symm) ρ

theorem equivalent :
    Equivalent (action S.body S.valid (decodeReport ∘ u))
      (action T.body T.valid (decodeReport ∘ v)) := by
  obtain ⟨e,h,a⟩ := H
  exact h.equivalent _ _ (fun i => congrArg decodeReport (a i).symm)

theorem trace (ρ : Operator (2^q)) :
    (discard S.body S.valid).apply ρ = (discard T.body T.valid).apply ρ := by
  obtain ⟨_,h,_⟩ := H
  exact h.discard_eq ρ

theorem trace_joint (r : ℕ) (ρ : Operator (2^q*r)) :
    (withReference (discard S.body S.valid) r).apply ρ =
      (withReference (discard T.body T.valid) r).apply ρ := by
  obtain ⟨_,h,_⟩ := H
  exact h.discard_joint r ρ

theorem effect (b : Bool) :
    readEffect (binary S.body S.valid (fun h => (u h).headD false)) b =
      readEffect (binary T.body T.valid (fun h => (v h).headD false)) b := by
  obtain ⟨e,h,a⟩ := H
  exact h.binary_eq _ _ (fun i => congrArg (fun z : Message => z.headD false) (a i).symm) b

theorem test (b : Bool) {r : ℕ} (ρ : JointOperator (2^q) r) :
    (binary S.body S.valid (fun h => (u h).headD false)).branch b ρ =
      (binary T.body T.valid (fun h => (v h).headD false)).branch b ρ := by
  obtain ⟨e,h,a⟩ := H
  exact h.binary_joint _ _ (fun i => congrArg (fun z : Message => z.headD false) (a i).symm) b ρ

end Aligned
end
end OwfCommit.PrintedCircuit.Static.Window
