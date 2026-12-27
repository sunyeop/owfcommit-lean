import OwfCommit.Recording.TrialSubspace.Words
import OwfCommit.Recording.TrialWires.Port

/-! Serialized blank extension for both physical slot layouts. -/
namespace OwfCommit.TrialSubspace

open StackProgramCode StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmFlush WordAlgorithmRelease WordAlgorithmChoose
open WordAlgorithmBit (uniformBits)
open GateArithmeticPacket (cat)
open CoherentSimulationPad (port port_basis zeros memory)
open FiniteGateSet (basis)
open OpeningNativeControl (bits encoding_at)
open TrialSubspace.Emit (Decoder)
open TrialWireValid (start)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r p j k m : X → ℕ} {u : X → Word}

private theorem append_false {p : ℕ} (v : Bits p) (m : ℕ) :
    List.ofFn (Fin.append v (zeros m)) = List.ofFn v ++ List.replicate m false := by
  rw [List.ofFn_add]
  simp [zeros]

private theorem encoded_false {p : ℕ} (v : Bits p) : bits false v = Fin.append v (zeros 2) := by
  funext i
  refine Fin.addCases (fun z => ?_) (fun z : Fin 2 => ?_) i <;> simp [bits,zeros]

theorem port_decoder (fit : Fits r u) (M : Computes r u (digits m)) :
    Decoder r u (fun i v => (basis (p i + m i)).symm
      (port rfl (zeros (m i)) (basis (p i) v))) (fun _ b => List.ofFn b) := by
  intro Y s a b v H V
  apply (cat H.fit V (H.get (uniformBits fit M false))).output
  intro i
  simp only [port_basis,memory,Fin.cast_eq_self,Equiv.symm_apply_apply,append_false]

theorem start_decoder (fit : Fits r u) (J : Computes r u (digits j))
    (K : Computes r u (digits k)) :
    Decoder r u (fun i v => (basis (p i + j i + 2 + (k i + 2))).symm
      (start rfl (j i) (k i) (basis (p i) v))) (fun _ b => List.ofFn b) := by
  intro Y s a b v H V
  have j₀ := cat H.fit V (H.get (uniformBits fit J false))
  have j₁ := cat H.fit j₀ (H.get (uniformBits fit (number fit 2) false))
  apply (cat H.fit j₁ (H.get (uniformBits fit (plus fit K (number fit 2)) false))).output
  intro i
  simp only [start,Function.Embedding.trans_apply,port_basis,memory,Fin.cast_eq_self,
    Equiv.symm_apply_apply,encoding_at,encoded_false,append_false]

end
end OwfCommit.TrialSubspace
