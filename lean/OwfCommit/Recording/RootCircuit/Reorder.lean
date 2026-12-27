import OwfCommit.Recording.RootCircuit.Port
import OwfCommit.Recording.RootCircuit.Verdict

/-! A plan in a fixed-width sender embedding yields a coherent tagged
instrument on that sender. The controller's verdict bit is directly
available to the repair test. -/
namespace OwfCommit.RootCircuitReorder

open Matrix ClassicalInteraction SimulatorCost FiniteGateSet
open MeasuredProgramPlan RepairOperation RootCircuitHistory RootCircuitFine
open RootCircuitPort RootCircuitVerdict
open SimulationBranchSpec (start finish Realization)
open CoherentSimulationPad (port zeros port_basis memory)
open CircuitWiring (rename)
open TrialWireLayout (Recorded)
open ProverResponseLaw (insert)
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {p d : ℕ} (c b : ℕ)

def suffix : Fin (2^b) ↪ Bits (c+(b+2)) where
  toFun u := Fin.append (zeros c) (Fin.append ((basis b).symm u) (zeros 2))
  inj' := by
    intro x y eq
    apply (basis b).symm.injective
    funext i
    have h := congrFun eq (Fin.natAdd c (Fin.castAdd 2 i))
    simpa only [Fin.append_right,Fin.append_left] using h

theorem suffix_zero : suffix c b 0 = zeros (c+(b+2)) := by
  funext i
  change Fin.append (zeros c) (Fin.append ((basis b).symm 0) (zeros 2)) i = false
  rw [CoherentSimulationPad.unzero]
  revert i
  refine Fin.addCases (fun i => ?_) (fun i => ?_)
  · rw [Fin.append_left]
    rfl
  · rw [Fin.append_right]
    revert i
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · rw [Fin.append_left]
      rfl
    · rw [Fin.append_right]
      rfl

theorem suffix_bit (u : Fin (2^b)) (i : Fin b) :
    suffix c b u (Fin.natAdd c (Fin.castAdd 2 i)) = (PermutationDecoder.binary b).symm u i := by
  simp only [suffix,Function.Embedding.coeFn_mk,Fin.append_right,Fin.append_left,
    basis,NPFastBinary.binary_eq]

theorem link (dim : 2^p = d) {q : ℕ} (width : q = p+c)
    (fit : 2^(p+c) ≤ 2^q) (u : Fin (2^b)) (i : Fin d) :
    (basis _).symm (port dim (suffix c b u) i) ∘ move p c b width =
      (basis _).symm (CanonicalFlagCoordinates.address fit
        (finProdFinEquiv (port dim (zeros c) i,u))) := by
  subst q
  have id (a : Fin (2^(p+c))) : Fin.castLEEmb fit a = a := Fin.ext rfl
  rw [CanonicalFlagCoordinates.basis_address,id,port_basis,port_basis,
    Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact move_bits p c b _ _ _

variable (dim : 2^p = d)
  (W : PhysicalWorkspace.Program (2^(p+c)))

abbrev width : Nat.clog 2 (2^(p+c)) = p+c := Nat.clog_pow _ _ Nat.one_lt_two

def word := rename (move p c W.bits (width (p := p) c)) W.forward

theorem length : (word c W).length = W.forward.length := by
  simp [word,rename]

theorem columns_at {A : Type} [Fintype A] (tag : A ↪ Fin (2^W.bits)) (K : A → Operator d)
    (H : run W.forward * insert ((port dim (zeros c)).trans (start W)) =
      ∑ a, insert ((port dim (zeros c)).trans (finish W (tag a))) * K a) :
    run (word c W) * insert (port dim (zeros (c+(W.bits+2)))) =
      ∑ a, insert (port dim (suffix c W.bits (tag a))) * K a := by
  apply relocate _ (move_onto p c W.bits (width (p := p) c))
    _ _ _ (fun a => port dim (suffix c W.bits (tag a))) K W.forward _ _ H
  · intro i
    rw [← suffix_zero]
    exact link c W.bits dim (width (p := p) c) (Nat.le_pow_clog Nat.one_lt_two _) 0 i
  · intro a i
    exact link c W.bits dim (width (p := p) c) (Nat.le_pow_clog Nat.one_lt_two _) (tag a) i

variable {X : Type} [Fintype X] {k t : ℕ} (P : Plan X (2^(p+c)) k)
  (test : X → Bool) (I : Instrument X d)
  (ok : Exact (port dim (zeros c)) P t I)
  (R : Realization W (RootCircuitVerdict.controller P test) t)

local notation "J₀" => (fine P (port dim (zeros c)) t I ok)

include R in
/-- An actual coherent word with freshly encoded history labels. The
verdict wire tests the coarse label without distinguishing equal outputs. -/
theorem recorded :
    ∃ tag : (Σ x, Fin ((J₀).rank x)) ↪ Bits (c+(W.bits+2)),
      Recorded J₀ dim tag (word c W) ∧
      ∀ x j, tag ⟨x,j⟩ (Fin.natAdd c (Fin.castAdd 2 ⟨0,W.positive⟩)) = test x := by
  obtain ⟨tag,hflag,hword⟩ :=
    RootCircuitVerdict.columns P test R (port dim (zeros c)) I ok
  let packed := tag.trans (suffix c W.bits)
  refine ⟨code P (port dim (zeros c)) t I packed ok,?_,?_⟩
  · exact RootCircuitFine.recorded P (port dim (zeros c)) t I ok packed dim (word c W)
      (columns_at c dim W tag _ hword)
  · intro x j
    let p := index P t x j
    change suffix c W.bits (tag p.val) (Fin.natAdd c (Fin.castAdd 2 ⟨0,W.positive⟩)) = _
    rw [suffix_bit,hflag]
    exact congrArg test p.property


end
end OwfCommit.RootCircuitReorder
