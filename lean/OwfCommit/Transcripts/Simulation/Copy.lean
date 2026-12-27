import OwfCommit.Circuits.GateLists.Gates
import OwfCommit.Extraction.CHV.StartupWirePadding
import OwfCommit.Simulation.RetainedFields

/-!
# A circuit readout for records stored on specified wires

Append k zero wires to the p private wires. A sequence of k CNOTs writes
the selected private basis bits onto them. Measure just the new wires,
return the classical value, and retain the private wires. The channel
identity includes all coherences inside each reported value.
-/
namespace OwfCommit.TranscriptBridge.Copy
open ClassicalInteraction Matrix SimulatorCost OutputChannel
open FiniteGateSet CircuitGates
open CHVStartupWirePadding (pairBasis pairBasis_apply)
open RetainedView (record)
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

variable {p k : ℕ} (pick : Fin k → Fin p)

private theorem apart (i : Fin p) (t : Fin k) : Fin.castAdd k i ≠ Fin.natAdd p t := by
  intro e
  have h := congrArg Fin.val e
  change i.val = p + t.val at h
  omega

private def gate (t : Fin k) : Step gates (2^(p+k)) :=
  stepOf (.cnot (Fin.castAdd k (pick t)) (Fin.natAdd p t) (apart _ _)) false

/-- A fixed list of wire pairs. No location depends on a basis value. -/
def circuit : Circuit (p+k) := place k ((List.finRange k).map (gate pick))

theorem circuit_size : (circuit pick).size ≤ k * (10 * (p+k+1)^3) :=
  (circuit pick).size_le

private theorem append_update (x : Bits p) (y : Bits k) (t : Fin k) (z : Bool) :
    Function.update (Fin.append x y) (Fin.natAdd p t) z =
      Fin.append x (Function.update y t z) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Function.update_of_ne (apart i t),Fin.append_left,Fin.append_left]
  · by_cases h : i = t
    · subst i
      simp
    · have ne : Fin.natAdd p i ≠ Fin.natAdd p t := by
        intro e
        apply h
        exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
      rw [Function.update_of_ne ne,Fin.append_right,Fin.append_right,Function.update_of_ne h]

private abbrev pair (x : Bits p) (y : Bits k) :=
  pairBasis p k (basis p x,basis k y)

private theorem step (x : Bits p) (y : Bits k) (t : Fin k) (j : Fin (2^(p+k))) :
    run [gate pick t] j (pair x y) =
      if j = pair x (Function.update y t (xor (y t) (x (pick t)))) then 1 else 0 := by
  obtain ⟨b,rfl⟩ := (basis _).surjective j
  simp only [run,Matrix.one_mul,gate,step_forward,pair,pairBasis_apply,
    Equiv.symm_apply_apply,cnot_entry,Fin.append_left,Fin.append_right,append_update,
    Equiv.apply_eq_iff_eq]

private def written (s : List (Fin k)) (x : Bits p) (y : Bits k) : Bits k :=
  fun t => if t ∈ s then xor (y t) (x (pick t)) else y t

private theorem action (s : List (Fin k)) (hs : s.Nodup) (x : Bits p) (y : Bits k)
    (j : Fin (2^(p+k))) :
    run (s.map (gate pick)) j (pair x y) =
      if j = pair x (written pick s x y) then 1 else 0 := by
  induction s generalizing y with
  | nil =>
    have nil : written pick [] x y = y := by funext t; simp [written]
    simp [nil,run,Matrix.one_apply]
  | cons t rest ih =>
    have nf := List.nodup_cons.mp hs
    let w := Function.update y t (xor (y t) (x (pick t)))
    have eq : written pick rest x w = written pick (t::rest) x y := by
      funext c
      by_cases e : c = t
      · subst c
        simp [written,w,nf.1]
      · simp [written,w,e]
    rw [List.map_cons,← List.singleton_append,run_append,Matrix.mul_apply]
    simp only [step,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_univ,
      ite_true]
    rw [← eq]
    exact ih nf.2 w

/-- The reported value consists of the selected basis bits in order. -/
def field (i : Fin (2^p)) : Fin (2^k) := basis k ((basis p).symm i ∘ pick)

private def zero (k : ℕ) : Fin (2^k) := basis k (fun _ => false)

def prepare : RewindCircuit.Rect (2^p) (2^(p+k)) :=
  fun j i => if j = pairBasis p k (i,zero k) then 1 else 0

/-- This identity is on columns of the coherent gate array, before the
measurement of the fresh wires. -/
theorem coherent (j : Fin (2^(p+k))) (i : Fin (2^p)) :
    ((circuit pick).matrix * (prepare (p := p) (k := k))) j i =
      if j = pairBasis p k (i,field pick i) then 1 else 0 := by
  rw [circuit,place_matrix _ _ (by simp),Matrix.mul_apply]
  simp only [prepare,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  obtain ⟨x,rfl⟩ := (basis _).surjective i
  have full : written pick (List.finRange k) x (fun _ => false) = x ∘ pick := by
    funext t
    simp [written]
  have h := action pick (List.finRange k) (List.nodup_finRange _) x (fun _ => false) j
  simpa only [pair,full,field,Equiv.symm_apply_apply,zero] using h

/-- Computational basis measurement of the trailing register, expressed
in private-by-classical output coordinates. -/
def measure (p : ℕ) (c : Fin (2^k)) : RewindCircuit.Rect (2^(p+k)) (2^p * 2^k) :=
  fun i j =>
    let z := (pairBasis p k).symm j
    if i = finProdFinEquiv z ∧ c = z.2 then 1 else 0

def kraus (c : Fin (2^k)) : RewindCircuit.Rect (2^p) (2^p * 2^k) :=
  measure p c * ((circuit pick).matrix * prepare)

theorem kraus_eq (c : Fin (2^k)) : kraus pick c = (record (field pick)).kraus c := by
  ext i j : 1
  rw [kraus,Matrix.mul_apply]
  simp only [coherent,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    measure,Equiv.symm_apply_apply]
  change (if i = finProdFinEquiv (j,field pick j) ∧ c = field pick j then (1 : ℂ) else 0) =
    if i = finProdFinEquiv (j,c) ∧ c = field pick j then 1 else 0
  by_cases h : c = field pick j <;> simp [h]

def channel : Channel (2^p) (2^p * 2^k) where
  rank := 2^k
  kraus := kraus pick
  complete := by
    simp only [kraus_eq]
    exact (record (field pick)).complete

theorem channel_eq : channel pick = record (field pick) := by
  unfold channel record
  congr 1
  exact funext (kraus_eq pick)

end
end OwfCommit.TranscriptBridge.Copy
