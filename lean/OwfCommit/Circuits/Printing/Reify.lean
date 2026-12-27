import OwfCommit.Circuits.Printing.Compile

/-!
# Recovering a fixed-layout block from a native family

The only input is the unary printer and its correctness on the native
circuit parser. The wire counts and the ordered gate list are recovered
by reading fields of its output.
-/
namespace OwfCommit.PrintedCircuit.Static

open CanonicalCircuit (Packet readCircuit readCircuit_iff)
open FrontierCircuit (interpret)
open CircuitStandardControl (layout)
open UniformTuringMachine (Polynomial unary_iff)
open CircuitTMReverse (Uniform)
open VerifierInputWalk (Steps)
open GateStream (rawStep encodeStep)
open WordAlgorithmCalc (Computes)
open WordAlgorithmPair (pack pair head tail)
open WordAlgorithmJoin (digits)
open WordAlgorithmFlush (fits_of_computes)
open CircuitBasis (publicFits)
open Cslib.Quantum (Circuit)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

theorem recover {s : Message} {q} (C : Circuit q) (h : readCircuit s = some ⟨q,C⟩) :
    ∃ w : Steps q, s = (⟨q,w⟩ : Packet).code ∧ interpret w = C := by
  obtain ⟨⟨a,w⟩,u,v⟩ := readCircuit_iff.mp h
  rw [Packet.placed,Packet.circuit_eq] at v
  dsimp only at v
  cases v
  exact ⟨w,u,rfl⟩

theorem strip {q a t : ℕ → ℕ} {w : ∀ n, Steps (t n)}
    (p : Uniform (fun n => pack (q n) (pack (a n) (⟨t n,w n⟩ : Packet).code))) :
    Uniform (fun n => layout (q n) (a n) (w n)) := by
  let z := fun n => WordAlgorithmSequence.serial encodeStep ((w n).map rawStep)
  have h : Computes id (digits id) (pair q (pair a (pair t z))) := p.computes
  have f := fits_of_computes h publicFits
  have u := h.seq (tail f)
  have i := fits_of_computes u publicFits
  have v := u.seq (tail i)
  have j := fits_of_computes v publicFits
  exact Uniform.of_computes (WordAlgorithmPair.mk publicFits (h.seq (head f))
    (WordAlgorithmPair.mk publicFits (u.seq (head i)) (v.seq (tail j))))

theorem reify (F : Family) (h : F.Uniform) :
    ∃ B : CircuitStandardControl.Block F.data, board B = F := by
  obtain ⟨s,p,r⟩ := h.printed
  choose w e g using fun n => recover (F.device n) (r n)
  have u := (unary_iff _).mp p
  have f : s = fun n => (⟨_,w n⟩ : Packet).code := funext e
  rw [f] at u
  refine ⟨⟨F.work,w,strip u⟩,?_⟩
  change (⟨F.data,F.work,fun n => interpret (w n)⟩ : Family) = _
  rw [show (fun n => interpret (w n)) = F.device from funext g]

end
end OwfCommit.PrintedCircuit.Static
