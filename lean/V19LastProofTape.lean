import V19BootProofTape
import V19CoherentProofShape
import V19BootProofPanel

/-! Read fixed-width rows from the physical trace and truncate them to
the original slot width. A short input is completed with zeroes. -/
namespace OwfCommit.V19LastProofTape

open ClassicalInteraction
open V19StackProofCode (Word)
open V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofMul
open V19RoutineProofFlush (fits_of_computes)
open V19RoutineProofPair (pack pair pack_len)
open V19RoutineProofScan (project prefixLen wrap)
open V19RoutineProofPredicate (natLt iteWord)
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine)
open V19DecodeProofList (Commands)
open V19HonestProofBits (len)
open V19GateStream (rawStep)
open V19DecodeProofWalk (Steps)
open V19ScheduleProofPlan (Plan pad pad_read bytes bytes_length)
open V19CoherentProofShape (Setup physical bits of_bits zeroes)
open V19BootProofScript (History)
open V19BootProofTape (Tape)
open V19CircuitProofTable (room lift source extended)
open V19RoutineProofSlice (take drop)
open V19RoutineProofTable (Given table)
open V19RoutineProofLoop (Range)
open V19RoutineProofSum (numEq)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2300

def part (n : ℕ) (v : Word) : Bits n := bits n ((v ++ zeroes n).take n)

theorem asList (n : ℕ) (v : Word) : List.ofFn (part n v) = (v ++ zeroes n).take n := by
  apply of_bits
  rw [List.length_take,List.length_append,V19CoherentProofShape.zeroes_len]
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
    rw [V19BootProofTape.bytes_split h i,List.drop_eq_getElem_cons il]
    simp only [bytes,List.flatMap_cons,List.append_assoc]
  have size : (bytes (h.take i)).length = i*k := by simp [min_eq_left il.le]
  simp only [read,List.getElem_map,List.getElem_finRange]
  change part e (((bytes h ++ v).drop (i*k)).take k) = pad e h[i]
  rw [pre,List.append_assoc,List.drop_left' size,List.take_left' List.length_ofFn]
  apply List.ofFn_injective
  rw [asList]
  exact V19BootProofTape.padded ..

variable {X : Type} {r e k t : X → ℕ} {u v : X → Word} {h : ∀ i, History (k i)}

theorem part_code (input : Fits r u) (E : Computes r u (digits e)) (V : Computes r u v) :
    Computes r u (fun x => List.ofFn (part (e x) (v x))) := by
  apply (take input (cat input V (V19RoutineProofBit.uniformBits input E false)) E).output
  exact fun _ => (asList ..).symm

theorem read_code (input : Fits r u) (E : Computes r u (digits e)) (K : Computes r u (digits k))
    (T : Computes r u (digits t)) (V : Computes r u v) :
    Tape r u (fun x => read (e x) (k x) (t x) (v x)) := by
  refine ⟨E,numEq T (fun _ => (length_read ..).symm),?_⟩
  let F := room input T
  let J := V19CircuitProofTable.index input T
  have width := lift input T K
  have data := (V19RoutineProofPair.tail F).seq (V.restrict (fun i : Range t => i.1))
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
end OwfCommit.V19LastProofTape
