import OwfCommit.Circuits.Printing.Partition
import OwfCommit.Circuits.Printing.Clean
import OwfCommit.Circuits.Printing.Measure

/-!
# Every physical row of a deferred adaptive circuit

This calculation takes place before any partial trace. The first part
of the output labels the work result, the history and the two auxiliary
bits. The remaining part has a unique allowed label, independent of the
private input, the reference register and the history.
-/
namespace OwfCommit.PrintedCircuit.Static

open ClassicalInteraction
open CircuitDefer (Program blank E)
open FreshAncilla (suffix volume)
open CHVStartupWirePadding (pairBasis)
open AdaptiveInstructionLayer (sector)

open private OwfCommit.FreshAncilla.entry OwfCommit.FreshAncilla.sector_address
  OwfCommit.FreshAncilla.blank_suffix from OwfCommit.Circuits.Ancillas.Port
open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
set_option maxRecDepth 2800

variable {q w s : ℕ}

theorem grouping (q w s : ℕ) : q + (w+s+2) = q+w+s+2 := by omega

theorem slot_eq (i : Fin (2^q)) (z : Fin (2^(w+s+2))) :
    port (grouping q w s) i z =
      Fin.cast (volume q w s).symm (finProdFinEquiv (i,z)) := by
  apply Fin.ext
  rw [port,Fin.val_cast,Fin.val_cast,pair_val]
  change _ = z.val + 2^(w+s+2) * i.val
  ring

theorem raw_slice (A : Program (q+w) s) (b : Fin (2^(w+s+2))) (i j : Fin (2^q)) :
    SimulatorCost.run (CircuitDefer.compile A)
      (port (grouping q w s) i b) (port (grouping q w s) j 0) =
        FreshAncilla.operator A b i j := by
  rw [slot_eq,slot_eq,OwfCommit.FreshAncilla.entry]
  rw [← OwfCommit.FreshAncilla.blank_suffix w s,
    ← OwfCommit.FreshAncilla.sector_address,Fin.cast_cast,Fin.cast_refl,
    OwfCommit.NativeResponseSectors.multiply_insert]
  rfl

variable {F : Family} {W : Writer} {v : Message} {A : Program (q+w) s}

theorem Clean.raw (h : Clean W F) (a : W.output v = (deferred A).packet.code)
    (e : q+w+s+2 ≤ F.data v.length) (b : Fin (2^(w+s+2)))
    (z : Fin (2^F.extra v.length (q+w+s+2))) :
    F.K v.get (F.reduced (grouping q w s) e) (F.rows (grouping q w s) e (b,z)) =
      if z = F.rest v.get (q+w+s+2) then FreshAncilla.operator A b else 0 := by
  have key : F.K v.get e z = if z = F.rest v.get (q+w+s+2)
      then SimulatorCost.run (CircuitDefer.compile A) else 0 :=
    h.row v (deferred A).packet a e z
  ext i j : 1
  rw [F.K_rows (grouping q w s) e,key]
  split
  · exact raw_slice A b i j
  · rfl

end
end OwfCommit.PrintedCircuit.Static
