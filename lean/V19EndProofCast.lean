import V19BootProofWord
import V19FlowProofLocal
import V19DecodeProofLoad

/-! A measured word whose physical ancillas are the final wires, with an
arbitrary parenthesization of the register widths. -/
namespace OwfCommit.V19EndProofCast
open V19BootProofWord
open V19FiniteGateSet SimulatorCost Matrix
open V19DecodeProofWalk (Steps)
open V19GateStream (rawStep)
open V19FlowProofLocal (block)
open V19CoherentProofPad (zeros unzero)
open V19CHVStartupWirePadding (pairBasis pairBasis_apply)
open private OwfCommit.NativeResponseSectors.multiply_insert from NativeResponseSectors
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {p e d : ℕ}
def asWord (p e : ℕ) (eq : d = p+e) (g : Steps d) :=
  V19BridgeProofBlock.word p e (eq ▸ g)

theorem asWord_raw (eq : d = p+e) (g : Steps d) :
    V19DecodeProofLoad.instructions (asWord p e eq g) = g.map rawStep := by
  subst d
  exact V19DecodeProofLoad.cast_raw (pow_add 2 p e) g

theorem asWord_blank (eq : d = p+e) (g : Steps d) :
    ∀ i, (asWord p e eq g).blank i = finProdFinEquiv (i,0) := fun _ => rfl

theorem read (eq : d = p+e) (g : Steps d) (x y : Bits p) (a : Bits e)
    (xx yy : Bits d)
    (input : List.ofFn xx = List.ofFn x ++ List.replicate e false)
    (output : List.ofFn yy = List.ofFn y ++ List.ofFn a) :
    block (asWord p e eq g) a (basis _ y) (basis _ x) =
      run g (basis _ yy) (basis _ xx) := by
  subst d
  rw [show block (asWord p e rfl g) a (basis _ y) (basis _ x) =
      (run g * ProverResponseLaw.insert (position p (e := e) 0))
        (position p (basis e a) (basis p y)) (basis p x) from
    columns p e g _ _ _, OwfCommit.NativeResponseSectors.multiply_insert]
  have same (b : Bits (p+e)) (i : Fin (2^(p+e)))
      (e : List.ofFn ((basis _).symm i) = List.ofFn b) : i = basis _ b := by
    rw [← List.ofFn_injective e, Equiv.apply_symm_apply]
  rw [same yy (position p (basis e a) (basis p y))
      (by rw [position_bits,Equiv.symm_apply_apply,Equiv.symm_apply_apply,output]),
    same xx (position p (e := e) 0 (basis p x)) (by rw [position_zero,Equiv.symm_apply_apply,input])]

theorem append {t : ℕ} (x : Bits p) (a : Bits e) (y : Bits t) :
    List.ofFn (Fin.append (Fin.append x a) y) = List.ofFn x ++ List.ofFn (Fin.append a y) := by
  simp [List.ofFn_fin_append]

end
end OwfCommit.V19EndProofCast
