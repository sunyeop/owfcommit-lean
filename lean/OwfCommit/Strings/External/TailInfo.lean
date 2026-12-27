import OwfCommit.Strings.External.TailBase
import OwfCommit.Strings.Loop
import OwfCommit.Machines.WordAlgorithms.Sum

/-! Every history, including a partial or padded history, can be used
by the command generator. The final encoding includes the length field. -/
namespace OwfCommit.LengthTail

open StringCommitment (Sender Row Public Uniform Generated indexWidth space sessionSteps pack save
  many_info bits_code cost_code begin_index)
open StackProgramCode (Word)
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmJoin (digits plus number)
open WordAlgorithmMul (times)
open WordAlgorithmSub (minus maximum)
open WordAlgorithmSum (numEq testLt)
open WordAlgorithmSlice (join)
open ProverInitializationScript (History)
open ProverInitializationTape (Tape)
open ProverInitializationRepeat (Info)
open ProverInitializationCoins (fair)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
set_option maxRecDepth 2800

def encode {d j : ℕ} (y : Length d j × Row) := pack y.1.val y.2

variable {P : BitProtocol} {U : ℕ → ℕ} {A : Sender U}
    {X : Type} {r n : X → ℕ} {u : X → Word}
    {i : ∀ z, Fin (U (n z))} {x : X → Row}
    {h : ∀ z, History (space P A (n z))}

theorem choose_code (M : Generated U) {v : ∀ z, Bits (indexWidth (U (n z)))}
    (F : Fits r u) (N : Computes r u (digits n))
    (I : Computes r u (digits fun z => (i z).val))
    (V : Computes r u (fun z => List.ofFn (v z))) :
    Computes r u (digits fun z => (choose (i z) (v z)).val) := by
  have J := begin_index (v := v) M F N V
  have D := maximum F (plus F I (number F 1)) J
  have L := M.get F N
  apply numEq (testLt F D L D L)
  intro z
  simp only [choose,clamp]
  split
  · next lt => exact (min_eq_right lt.le).symm
  · next ge => exact (min_eq_left (le_of_not_gt ge)).symm

theorem stage_info (ok : Public P) (a : Uniform A)
    {l : ∀ z, Length (U (n z)) (i z).val}
    (F : Fits r u) (N : Computes r u (digits n))
    (I : Computes r u (digits fun z => (i z).val))
    (L : Computes r u (digits fun z => (l z).val))
    (V : Computes r u (fun z => save (x z))) (H : Tape r u h) :
    Info r u (fun _ => encode) (fun z => stage P A (n z) (i z) (x z) (l z)) h := by
  have R := minus F L (plus F I (number F 1))
  have T := times F R ((cost_code ok).get F N)
  have S := ProverInitializationBind.limit F T H
    (many_info ok a (x := x) F N R V H)
    (many_info ok a (x := x) F N R V (H.first F T))
  exact ⟨S.gates,join F L S.value⟩

theorem tail_info (ok : Public P) (a : Uniform A) (M : Generated U)
    (F : Fits r u) (N : Computes r u (digits n))
    (I : Computes r u (digits fun z => (i z).val))
    (V : Computes r u (fun z => save (x z))) (H : Tape r u h) :
    Info r u (fun _ => encode) (fun z => tail P A (n z) (i z) (x z)) h := by
  have one := number F 1
  have W := a.width.get F N
  have E := (bits_code M).get F N
  have S := ProverInitializationAccess.tape F W E H
  let v := fun z => (fair (A.width (n z)) (space P A (n z))
    (indexWidth (U (n z)))).value ((h z).take 1)
  have B := (ProverInitializationAccess.tape F W E (H.first F one)).value
  have L := choose_code (i := i) (v := v) M F N I B
  unfold tail
  apply ProverInitializationBind.bind F one H S
  exact stage_info ok a (i := i) (l := fun z => choose (i z) (v z)) (x := x)
    F N I L V (H.rest F one)

theorem unpack {d j : X → ℕ} {y : ∀ z, Length (d z) (j z) × Row} (F : Fits r u)
    (E : Computes r u (fun z => encode (y z))) :
    Computes r u (digits fun z => (y z).1.val) ∧
    Computes r u (fun z => save (y z).2) := by
  obtain ⟨L,R⟩ := WordAlgorithmSlice.split (u := digits fun z => (y z).1.val)
    (v := fun z => save (y z).2) (WordAlgorithmFlush.fits_of_computes E F)
  exact ⟨E.seq L,E.seq R⟩

end
end OwfCommit.LengthTail
