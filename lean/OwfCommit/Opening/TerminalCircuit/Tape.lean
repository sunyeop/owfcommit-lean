import OwfCommit.Arguments.Initialization.Tape
import OwfCommit.Simulation.Coherent.Shape
import OwfCommit.Arguments.Initialization.Panel

/-! Read fixed-width rows from the physical trace and truncate them to
the original slot width. A short input is completed with zeroes. -/
namespace OwfCommit.TerminalCircuitTape

open ClassicalInteraction
open StackProgramCode (Word)
open StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmPair (pack pair pack_len)
open WordAlgorithmScan (project prefixLen wrap)
open WordAlgorithmPredicate (natLt iteWord)
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine)
open VerifierInputList (Commands)
open HonestImplementationBits (len)
open GateStream (rawStep)
open VerifierInputWalk (Steps)
open RoundSchedulePlan (Plan pad pad_read bytes bytes_length)
open CoherentSimulationShape (Setup physical bits of_bits zeroes)
open ProverInitializationScript (History)
open ProverInitializationTape (Tape)
open GateArithmeticTable (room lift source extended)
open WordAlgorithmSlice (take drop)
open WordAlgorithmTable (Given table)
open WordAlgorithmLoop (Range)
open WordAlgorithmSum (numEq)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2300

def part (n : ℕ) (v : Word) : Bits n := bits n ((v ++ zeroes n).take n)

theorem asList (n : ℕ) (v : Word) : List.ofFn (part n v) = (v ++ zeroes n).take n := by
  apply of_bits
  rw [List.length_take,List.length_append,CoherentSimulationShape.zeroes_len]
  omega

theorem part_append {n : ℕ} (x : Bits n) (tail : Word) :
    part n (List.ofFn x ++ tail) = x := by
  apply List.ofFn_injective
  rw [asList,List.append_assoc,List.take_left' List.length_ofFn]

def read (e k t : ℕ) (v : Word) : History e :=
  (List.finRange t).map fun j => part e ((v.drop (j.val*k)).take k)

@[simp] theorem length_read (e k t : ℕ) (v : Word) : (read e k t v).length = t := by
  simp [read]

theorem unpack {k : ℕ} (e t : ℕ) (h : History k) (l : h.length = t) (v : Word) :
    read e k t (bytes h ++ v) = h.map (pad e) := by
  subst t
  apply List.ext_getElem
  · simp
  intro i hi hj
  have il : i < h.length := by simpa using hj
  have pre : bytes h ++ v = bytes (h.take i) ++ List.ofFn h[i] ++ (bytes (h.drop (i+1)) ++ v) := by
    rw [ProverInitializationTape.bytes_split h i,List.drop_eq_getElem_cons il]
    simp only [bytes,List.flatMap_cons,List.append_assoc]
  have size : (bytes (h.take i)).length = i*k := by simp [min_eq_left il.le]
  simp only [read,List.getElem_map,List.getElem_finRange]
  change part e (((bytes h ++ v).drop (i*k)).take k) = pad e h[i]
  rw [pre,List.append_assoc,List.drop_left' size,List.take_left' List.length_ofFn]
  apply List.ofFn_injective
  rw [asList]
  exact ProverInitializationTape.padded ..

variable {X : Type} {r e k t : X → ℕ} {u v : X → Word} {h : ∀ i, History (k i)}

theorem part_code (input : Fits r u) (E : Computes r u (digits e)) (V : Computes r u v) :
    Computes r u (fun x => List.ofFn (part (e x) (v x))) := by
  apply (take input (cat input V (WordAlgorithmBit.uniformBits input E false)) E).output
  exact fun _ => (asList ..).symm

theorem read_code (input : Fits r u) (E : Computes r u (digits e)) (K : Computes r u (digits k))
    (T : Computes r u (digits t)) (V : Computes r u v) :
    Tape r u (fun x => read (e x) (k x) (t x) (v x)) := by
  refine ⟨E,numEq T (fun _ => (length_read ..).symm),?_⟩
  let F := room input T
  let J := GateArithmeticTable.index input T
  have width := lift input T K
  have data := (WordAlgorithmPair.tail F).seq (V.restrict (fun i : Range t => i.1))
  have D : Given r u t (fun x i =>
      List.ofFn (part (e x) (((v x).drop (i.val*k x)).take (k x)))) :=
    part_code F (lift input T E) (take F (drop F data (times F J width)) width)
  apply (table input T D).output
  intro x
  simp only [bytes,read,List.flatMap_map]

theorem change_width (input : Fits r u) (E : Computes r u (digits e)) (H : Tape r u h) :
    Tape r u (fun x => (h x).map (pad (e x))) := by
  have eq (x : X) := unpack (e x) _ (h x) rfl []
  simp only [List.append_nil] at eq
  exact (funext eq) ▸ read_code input E H.width H.length H.bits

end
end OwfCommit.TerminalCircuitTape
