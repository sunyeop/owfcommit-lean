import OwfCommit.Circuits.Adaptive.SenderInstall
import OwfCommit.Circuits.Adaptive.SenderPorts
import OwfCommit.Circuits.Adaptive.SenderCongr

/-!
# Commit, open and distinguish with measured source operations

Measurement addresses reserve two zero bits at the low end. A label
address, which is a basis index of the output register, has no such
padding. In particular no measurement of that register occurs when a
label is queried by the coherent opening test.
-/
namespace OwfCommit.AdaptiveSender

open NativeSenderOpening ProverInstruments ClassicalInteraction
open CircuitModel (Interface)
open CircuitModel.BitPrefix (law)
open CircuitBitPrefix (BitFrame)
open CircuitDefer (action record port)
open FiniteGateSet (basis)
open SenderMachine (Query)
open SharedOpening (decodeReport)
open NPRowCodec (encodeNat)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000
set_option maxRecDepth 3000

def address {s : ℕ} (h : Bits s) := encodeNat ((basis s h).val * 4)

theorem address_eq {s : ℕ} (h : Bits s) : encodeNat (record h).val = address h := by
  have z : basis 2 (CircuitDefer.blank 2) = 0 := CircuitBorn.zero_index 2
  rw [address,record,CanonicalFlagCoordinates.basis_append_val,z,Fin.val_zero,Nat.add_zero]
  rfl

theorem address_injective (s : ℕ) : Function.Injective (address (s := s)) := by
  intro h k e
  have z := congrArg (fun w => NPRowCodec.parseNat (w ++ [])) e
  simp only [address,NPRowCodec.parseNat_append,Option.some.injEq,Prod.mk.injEq] at z
  apply (basis s).injective
  exact Fin.ext (by omega)

namespace Family

variable (A : Family)

def send (n j : ℕ) (t : Transcript) (c : Message) : Action Message (2^A.data n) :=
  let w := (Query.send n j t c).encode
  action (A.operations n w) (A.ok n w) (fun h => decodeReport (A.answer n (w ++ address h)))

def prepare (n : ℕ) (t : Transcript) (c : Message) :=
  let w := (Query.prepare n t c).encode
  discard (A.operations n w) (A.ok n w)

def label (n : ℕ) (t : Transcript) (c : Message) (i : ℕ) : Bool × Message :=
  let z := A.answer n ((Query.label n t c).encode ++ encodeNat i)
  (z.headD false,z.drop 1)

def distinguish (n : ℕ) (t : Transcript) (c : Message) :=
  let w := (Query.read n t c).encode
  binary (A.operations n w) (A.ok n w) (fun h => (A.answer n (w ++ address h)).headD false)

def circuit (n : ℕ) : Circuit :=
  let w := (Query.source n).encode
  build (initial (A.operations n w) (A.ok n w)) (A.send n)
    (A.prepare n) (A.label n) (A.distinguish n)

variable {A} {I : Interface} {c k : ℕ}

namespace Installed

variable (H : A.Installed c k I)
include H

theorem start (n : ℕ) :
    I.sender n =
      build (port (A.operations n (Query.source n).encode)).initial
        (fun j t z => let w := (Query.send n j t z).encode;
          I.sendOn n w (I.select n (2^A.data n) w))
        (fun t z => (I.select n (2^A.data n) (Query.prepare n t z).encode).1.discard)
        (I.label n)
        (fun t z => let w := (Query.read n t z).encode;
          I.readOn n w (I.select n (2^A.data n) w)) := by
  exact congrArg (fun a : CircuitModel.Preparation =>
    build a.port.initial
      (fun j t z => let w := (Query.send n j t z).encode;
        I.sendOn n w (I.select n (2^a.bits) w))
      (fun t z => (I.select n (2^a.bits) (Query.prepare n t z).encode).1.discard)
      (I.label n)
      (fun t z => let w := (Query.read n t z).encode;
        I.readOn n w (I.select n (2^a.bits) w))) (H.initial n)

theorem select (n : ℕ) (w : Message) (f : BitFrame c k n w) (e : w.take 2 ≠ [false,false]) :
    I.select n (2^A.data n) w = (port (A.operations n w),true) := by
  rw [Interface.select,H.load n w f e]

theorem observed (n : ℕ) (w : Message) (f : BitFrame c k n w) {s : ℕ} (h : Bits s) :
    I.result n true (w ++ encodeNat (record h).val) = A.answer n (w ++ address h) := by
  rw [address_eq,Interface.result,ite_eq_left rfl,H.read n _ (f.append _)]

theorem same (P : BitProtocol) (n : ℕ) (cap : P.rounds n ≤ c*(n+1)^k)
    (live : Transcript → Bool) :
    law (I.sender n) P n live = law (A.circuit n) P n live ∧
      ∀ b, OpeningMixture.score (test (I.sender n) P n live) P n b =
        OpeningMixture.score (test (A.circuit n) P n live) P n b := by
  rw [H.start n,circuit]
  apply AdaptiveSender.congr
  · exact initial_eq _ _
  · intro j hj t z ρ
    have F := BitFrame.send (hj.trans_le cap) t z
    dsimp only
    rw [H.select n _ F (by change [false,true] ≠ [false,false]; decide)]
    apply CircuitDefer.port_run
    intro h
    simp only [H.observed n _ F h]
  · intro t z ρ
    rw [H.select n _ (BitFrame.prepare c k n t z) (by change [false,true] ≠ [false,false]; decide)]
    exact discard_eq _ (A.ok n (Query.prepare n t z).encode) ρ
  · intro t z i _
    rw [Interface.label,label,H.read n _ ((BitFrame.label c k n t z).append _)]
  · intro t z
    have F := BitFrame.read c k n t z
    dsimp only
    rw [H.select n _ F (by change [true,false] ≠ [false,false]; decide)]
    let w := (Query.read n t z).encode
    refine binary_eq (A.operations n w) (A.ok n w)
      (fun h => (A.answer n (w ++ address h)).headD false) true
      (fun i => (I.result n true (w ++ encodeNat i.val)).headD false) ?_
    intro h
    simp only [w,H.observed n _ F h]

end Installed
end Family
end
end OwfCommit.AdaptiveSender
