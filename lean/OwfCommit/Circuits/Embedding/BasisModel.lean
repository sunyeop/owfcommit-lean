import OwfCommit.Circuits.Embedding.BasisLayout
import OwfCommit.Circuits.Inverters.InverterForward

/-!
# Unary-generated unitary gate lists with basis input

One finite deterministic writer sees only the security parameter in
unary. It emits four unary widths and the whole chronological list of
physical gates, including their addresses and orientations. There are
no run-time enable inputs. Between the data register and two clean
ancilla banks, the input register holds the classical word `1^n 0 y`.
All randomness comes from the list of gates and final measurement.
-/
namespace OwfCommit.CircuitBasis

open UniformWordMachine (Machine)
open UniformInverter (Readout)
open StackProgramCompose (Outputs)
open StackProgramUnary (ones)
open WordAlgorithmJoin (digits number plus)
open WordAlgorithmPair (pack pair)
open WordAlgorithmSequence (serial)
open WordAlgorithmGrowth (Poly self const)
open WordAlgorithmCalc (Computes Fits)
open WordAlgorithmFlush (fits_of_computes)
open VerifierInputWalk (Steps)
open VerifierInputList (Commands)
open GateStream (rawStep encodeStep)
open CoherentSimulationShape (bits of_bits)
open CircuitInverter (Sized sized_iff)
open FairTapeMachine (append append_cells)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

def headWidth (d : ℕ → ℕ) (n : ℕ) := n + (d n + 1)
def ports (d c : ℕ → ℕ) (n : ℕ) := headWidth d n + c n

def header {d : ℕ → ℕ} (n : ℕ) (y : Bits (d n)) : Bits (headWidth d n) :=
  bits _ (pack n (List.ofFn y))

theorem header_list {d : ℕ → ℕ} (n : ℕ) (y : Bits (d n)) :
    List.ofFn (header (d := d) n y) = pack n (List.ofFn y) :=
  of_bits (by simp [headWidth])

def payload {d c : ℕ → ℕ} (n : ℕ) (y : Bits (d n)) (z : Bits (c n)) :
    Bits (ports d c n) := append (header (d := d) n y) z

theorem payload_list {d c : ℕ → ℕ} (n : ℕ) (y : Bits (d n)) (z : Bits (c n)) :
    List.ofFn (payload (d := d) (c := c) n y z) = pack n (List.ofFn y ++ List.ofFn z) := by
  rw [payload,append_cells,header_list]
  simp [pack]

def describe {k : ℕ} (d c q a : ℕ) (w : Steps k) :=
  pack d (pack c (pack q (pack a (serial encodeStep (w.map rawStep)))))

structure Family (d : ℕ → ℕ) where
  reserve : ℕ → ℕ
  data : ℕ → ℕ
  ancilla : ℕ → ℕ
  readout : Readout
  word : ∀ n, Steps (data n + (ports d reserve n + ancilla n))
  writer : Machine
  emits : ∀ n, Outputs writer n (ones n)
    (describe (d n) (reserve n) (data n) (ancilla n) (word n))

theorem publicFits : Fits id (digits (id : ℕ → ℕ)) :=
  WordAlgorithmJoin.fit.mpr (self id)

namespace Family
variable {d : ℕ → ℕ} (B : Family d)

def wires (n : ℕ) := B.data n + (ports d B.reserve n + B.ancilla n)

def cost (n : ℕ) := B.wires n + (B.word n).length + B.writer.fuel n

theorem size (n : ℕ) :
    B.wires n + (B.word n).length ≤ n + B.writer.fuel n := by
  obtain ⟨r,h,out⟩ := B.emits n
  have le := (B.writer.run_bounds h).1.trans (B.writer.run_bounds h).2
  rw [out] at le
  simp only [describe,WordAlgorithmSequence.serial,WordAlgorithmPair.pack_len,
    List.length_map] at le
  unfold wires ports headWidth
  omega

theorem polynomial : Poly id B.cost := by
  have p := (self id).fuel B.writer
  apply (((self id).add p).add p).mono
  exact fun n => Nat.add_le_add_right (B.size n) _

private theorem split {a : ℕ → ℕ} {v : ℕ → Message}
    (h : Computes id (digits id) (pair a v)) :
    Sized a ∧ Computes id (digits id) v := by
  have F := fits_of_computes h publicFits
  exact ⟨(sized_iff _).mpr (h.seq (WordAlgorithmPair.head F)),h.seq (WordAlgorithmPair.tail F)⟩

/-- Recover the uniform gate descriptors from the one public output. -/
theorem fields :
    Sized d ∧ Sized B.reserve ∧ Sized B.data ∧ Sized B.ancilla ∧
      Commands id (digits id) (fun n => (B.word n).map rawStep) := by
  have F := publicFits
  have H := WordAlgorithmInvoke.computes B.writer F (self id) B.emits
  unfold describe at H
  obtain ⟨D,J⟩ := split (a := d) H
  obtain ⟨C,K⟩ := split (a := B.reserve) J
  obtain ⟨Q,R⟩ := split (a := B.data) K
  exact ⟨D,C,Q,split (a := B.ancilla) R⟩

end Family

theorem head_sized {d : ℕ → ℕ} (D : Sized d) : Sized (headWidth d) := by
  have F := publicFits
  exact (sized_iff _).mpr (plus F (WordAlgorithmCalc.identity id (digits id))
    (plus F ((sized_iff _).mp D) (number F 1)))

theorem ports_sized {d c : ℕ → ℕ} (D : Sized d) (C : Sized c) : Sized (ports d c) :=
  (head_sized D).add C

/-- Release the entire chronological circuit, with no online data in
the generator's input. -/
theorem write {d c q a : ℕ → ℕ}
    (w : ∀ n, Steps (q n + (ports d c n + a n)))
    (D : Sized d) (C : Sized c) (Q : Sized q) (A : Sized a)
    (U : Commands id (digits id) (fun n => (w n).map rawStep)) :
    ∃ M : Machine, ∀ n, Outputs M n (ones n)
      (describe (d n) (c n) (q n) (a n) (w n)) := by
  have F := publicFits
  have bytes : Computes id (digits id) (fun n => describe (d n) (c n) (q n) (a n) (w n)) :=
    WordAlgorithmPair.mk F ((sized_iff _).mp D)
      (WordAlgorithmPair.mk F ((sized_iff _).mp C)
        (WordAlgorithmPair.mk F ((sized_iff _).mp Q)
          (WordAlgorithmPair.mk F ((sized_iff _).mp A) U)))
  exact WordAlgorithmRelease.machine bytes (fits_of_computes bytes F)

end
end OwfCommit.CircuitBasis
