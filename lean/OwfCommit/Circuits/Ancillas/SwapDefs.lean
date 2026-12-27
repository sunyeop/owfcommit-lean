import OwfCommit.Circuits.Interactions.Exchange
import OwfCommit.Circuits.Transcript.Pad

/-!
# A private log between preserved and temporary wires

Swap the temporary wires with an equally wide part of the log,
execute the original word on the first q+w wires, undo the swap,
and add the public mask by X gates on the log only.
-/
namespace OwfCommit.FreshAncilla

open CircuitExchange (word)
open VerifierInputWalk (Steps)
open CHVStartupWirePadding (padWord padStep_raw padWord_length)
open SimulatorCoinsInitWord (write write_length)
open GateStream (rawStep)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable (q w b : ℕ) (le : w ≤ b) (A : Steps (q+w)) (mask : Bits b)

def swapWord : Steps (q+b+w) :=
  word (q+b+w) q (q+b) w (Nat.add_le_add_left le q) le_rfl

theorem swapWidth : q+w+b = q+b+w := by omega

def paddedWord : Steps (q+b+w) := swapWidth q w b ▸ padWord b A

def arrangedWord : Steps (q+b+w) :=
  swapWord q w b le ++ paddedWord q w b A ++ swapWord q w b le

def loggedWord : Steps (q+b+w) :=
  arrangedWord q w b le A ++ padWord w (write (q+b) q (List.ofFn mask))

private theorem cast_raw {p n : ℕ} (e : p = n) (a : Steps p) :
    ((e ▸ a : Steps n).map rawStep) = a.map rawStep := by
  subst n
  rfl

theorem padded_raw : (paddedWord q w b A).map rawStep = A.map rawStep := by
  rw [paddedWord,cast_raw]
  simp only [padWord,List.map_map,Function.comp_def,padStep_raw]

theorem arranged_raw : (arrangedWord q w b le A).map rawStep =
    (swapWord q w b le).map rawStep ++ A.map rawStep ++ (swapWord q w b le).map rawStep := by
  rw [arrangedWord,List.map_append,List.map_append,padded_raw]

theorem logged_raw : (loggedWord q w b le A mask).map rawStep =
    (swapWord q w b le).map rawStep ++ A.map rawStep ++ (swapWord q w b le).map rawStep ++
      (write (q+b) q (List.ofFn mask)).map rawStep := by
  rw [loggedWord,List.map_append,arranged_raw]
  simp only [padWord,List.map_map,Function.comp_def,padStep_raw]

theorem arranged_length : (arrangedWord q w b le A).length = A.length + 6*w := by
  have e := congrArg List.length (arranged_raw q w b le A)
  simp only [List.length_map,List.length_append,swapWord,CircuitExchange.length] at e
  omega

theorem logged_length : (loggedWord q w b le A mask).length ≤ A.length + 6*w + b := by
  rw [loggedWord,List.length_append,arranged_length,padWord_length]
  exact Nat.add_le_add_left ((write_length _).trans_eq List.length_ofFn) _

end OwfCommit.FreshAncilla
