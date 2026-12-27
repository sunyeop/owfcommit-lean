import OwfCommit.Circuits.Printing.Suffix

/-!
# Routing a private register through a fresh disjoint block

The memory is the first p wires. The fresh block at the right has two
high controls, room for that same memory, and w low ancillas. All
intervening wires are left alone, including earlier output registers.
-/
namespace OwfCommit.PrintedCircuit

open CircuitExchange (word act first second outside)
open CircuitSimulatorTrace (coord)
open CHVStartupWirePadding (pairBasis)
open FiniteGateSet (basis)
open VerifierInputWalk (Steps)
open SimulatorCost (run)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000
set_option maxRecDepth 2400

variable {p g w n l : ℕ}

private def arrange (h : n = (p+g)+(p+w)) (i : Bits p) (m : Bits g) (s : Bits p)
    (j : Bits w) : Bits n :=
  fun k => Fin.append (Fin.append i m) (Fin.append s j) (Fin.cast h k)

private theorem transport (h : n = (p+g)+(p+w)) (i : Bits p) (m : Bits g)
    (s : Bits p) (j : Bits w) :
    act n 0 (p+g) p (by omega) (by omega) (arrange h i m s j) =
      arrange h s m i j := by
  subst n
  funext k
  refine Fin.addCases (fun a => ?_) (fun a => ?_) k
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · have f := first _ 0 (p+g) p (by omega) (by omega : p+g+p ≤ p+g+(p+w))
        (arrange rfl i m s j) a
      rw [show (⟨0+a.val,by omega⟩ : Fin (p+g+(p+w))) =
        Fin.castAdd (p+w) (Fin.castAdd g a) by apply Fin.ext; simp,
        show (⟨p+g+a.val,by omega⟩ : Fin (p+g+(p+w))) =
          Fin.natAdd (p+g) (Fin.castAdd w a) from rfl] at f
      rw [f]
      simp [arrange]
    · rw [outside _ _ _ _ _ _ _ _ (by simp) (by simp)]
      simp [arrange]
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · have f := second _ 0 (p+g) p (by omega) (by omega : p+g+p ≤ p+g+(p+w))
        (arrange rfl i m s j) a
      rw [show (⟨0+a.val,by omega⟩ : Fin (p+g+(p+w))) =
        Fin.castAdd (p+w) (Fin.castAdd g a) by apply Fin.ext; simp,
        show (⟨p+g+a.val,by omega⟩ : Fin (p+g+(p+w))) =
          Fin.natAdd (p+g) (Fin.castAdd w a) from rfl] at f
      rw [f]
      simp [arrange]
    · rw [outside _ _ _ _ _ _ _ _ (by simp; omega) (by simp)]
      simp [arrange]

def frame (i : Fin (2^p)) (b : Fin (2^l)) (a : Fin 4) (s : Fin (2^p)) (j : Fin (2^w)) :=
  pairBasis (p+l) (p+w+2) (pairBasis p l (i,b),coord p w (a,s,j))

def swap (p l w : ℕ) : Steps (p+l+(p+w+2)) :=
  word _ 0 (p+(l+2)) p (by omega) (by omega)

private theorem label (h : n = (p+g)+(p+w)) (i : Bits p) (m : Bits g)
    (s : Bits p) (j : Bits w) :
    (basis n (arrange h i m s j)).val =
      ((basis p i).val * 2^g + (basis g m).val) * 2^(p+w) +
      ((basis p s).val * 2^w + (basis w j).val) := by
  subst n
  change (CanonicalFlagCoordinates.basis _ (Fin.append (Fin.append i m) (Fin.append s j))).val = _
  rw [CanonicalFlagCoordinates.basis_append_val,CanonicalFlagCoordinates.basis_append_val,
    CanonicalFlagCoordinates.basis_append_val]

private theorem physical (i : Fin (2^p)) (b : Fin (2^l)) (a : Fin 4) (s : Fin (2^p))
    (j : Fin (2^w)) :
    frame i b a s j = basis _ (arrange (by omega) ((basis p).symm i)
      ((basis (l+2)).symm (pairBasis l 2 (b,a))) ((basis p).symm s) ((basis w).symm j)) := by
  apply Fin.ext
  rw [label]
  simp only [frame,pair_val,Equiv.apply_symm_apply]
  change (i.val * 2^l + b.val) * 2^(p+w+2) +
    (j.val + 2^w*s.val + 2^p*2^w*a.val) =
    (i.val * 2^(l+2) + (b.val * 2^2 + a.val)) * 2^(p+w) + (s.val * 2^w + j.val)
  simp only [pow_add]
  ring

theorem swap_col (i : Fin (2^p)) (b : Fin (2^l)) (a : Fin 4) (s : Fin (2^p))
    (j : Fin (2^w)) (k : Fin (2^(p+l+(p+w+2)))) :
    run (swap p l w) k (frame i b a s j) = if k = frame s b a i j then 1 else 0 := by
  rw [swap,physical,physical,CircuitExchange.action,transport]

theorem swap_row (i : Fin (2^p)) (b : Fin (2^l)) (a : Fin 4) (s : Fin (2^p))
    (j : Fin (2^w)) (k : Fin (2^(p+l+(p+w+2)))) :
    run (swap p l w) (frame i b a s j) k = if k = frame s b a i j then 1 else 0 := by
  rw [swap,physical,physical,← transport (n := p+l+(p+w+2)) (p := p) (g := l+2)
    (w := w) (by omega) ((basis p).symm s) _ ((basis p).symm i),CircuitExchange.row]

end OwfCommit.PrintedCircuit
