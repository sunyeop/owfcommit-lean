import OwfCommit.Recording.TrialWires.Valid

/-! Reassociate the physical slot widths into one blank ancillary
port. Reassociation changes no addresses and preserves the clock. -/
namespace OwfCommit.TrialWirePort

open ClassicalInteraction FiniteGateSet TrialSubspace RepairOperation
open OpeningNativeControl (encoding bits encoding_at)
open CoherentSimulationPad (port zeros port_basis memory)
open CanonicalFlagCoordinates (basis_append_val)
open TrialWireValid (start size)
open scoped Classical

noncomputable section
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {p d j k m t : ℕ} {Y : Type} [Fintype Y]

private theorem port_val (dim : 2^p = d) (a : ℕ) (i : Fin d) :
    (port dim (zeros a) i).val = i.val * 2^a := by
  rw [port_basis,basis_append_val,memory,Equiv.apply_symm_apply,
    CoherentSimulationPad.zero,Fin.val_cast,Fin.val_zero,Nat.add_zero]

private theorem encoded_val (i : Fin (2^p)) :
    (encoding false i).val = i.val * 2^2 := by
  obtain ⟨x,rfl⟩ := (basis p).surjective i
  have eq : bits false x = Fin.append x (zeros 2) := by
    funext a
    refine Fin.addCases (fun v => ?_) (fun v : Fin 2 => ?_) a
    · simp [bits]
    · simp [bits,zeros]
  rw [encoding_at,eq,basis_append_val,CoherentSimulationPad.zero,Fin.val_zero,Nat.add_zero]

abbrev extra (j k : ℕ) := j+2+(k+2)

theorem width (p j k : ℕ) : size p j k = 2^(p+extra j k) := by
  simp only [size,extra,Nat.add_assoc]

theorem aligned (dim : 2^p = d) (j k : ℕ) (i : Fin d) :
    Fin.cast (width p j k) (start dim j k i) = port dim (zeros (extra j k)) i := by
  apply Fin.ext
  rw [Fin.val_cast,start,Function.Embedding.trans_apply,port_val,
    Function.Embedding.trans_apply,encoded_val,port_val,port_val]
  simp only [extra,pow_add,Nat.mul_assoc]

theorem transport {D D' : ℕ} (h : D = D') (e : Fin d ↪ Fin D) (a : Fin d ↪ Fin D')
    (he : ∀ i, Fin.cast h (e i) = a i) (P : Run Y D m t) (E : Instrument Y d)
    (ok : Exact e P.plan t E) :
    ∃ Q : Run Y D' m t, Exact a Q.plan t E := by
  subst D'
  have same : e = a := by ext i : 1; exact he i
  exact ⟨P,same ▸ ok⟩

theorem align (dim : 2^p = d) (j k : ℕ)
    (P : Run Y (size p j k) m t) (E : Instrument Y d)
    (ok : Exact (start dim j k) P.plan t E) :
    ∃ Q : Run Y (2^(p+extra j k)) m t, Exact (port dim (zeros (extra j k))) Q.plan t E :=
  transport (width p j k) _ _ (aligned dim j k) P E ok

end
end OwfCommit.TrialWirePort
