import OwfCommit.Circuits.Uniform.CanonicalBytesPacket
import OwfCommit.Simulation.VerifierInput.Step

/-!
# Polynomial-time validation on arbitrary input tapes

A single TM0 checks the framing, canonical spelling and all gate addresses.
It computes only the acceptance bit, so it need not construct a matrix.
The tape is arbitrary and may be malformed.
-/
namespace OwfCommit.CanonicalCircuit

open CircuitFrames (unpack unpack_pack)
open UniformTuringMachine (Polynomial computes_iff)
open WordAlgorithmCalc (Fits Computes identity)
open WordAlgorithmFrame (leading decompose read_all)
open WordAlgorithmPair (pack pack_len)
open WordAlgorithmScan (prefixLen wrap)
open WordAlgorithmJoin (digits number)
open WordAlgorithmFields (guess)
open WordAlgorithmSequence (serial chunk)
open WordAlgorithmLoop (Range)
open GateArithmeticTable (room lift index)
open WordAlgorithmEqual (words)
open WordAlgorithmPredicate (iteWord natEq)
open VerifierInputField (peek after_pack suffix)
open FiniteGateSet (RawStep)
open GateStream (encodeStep)
open FrontierCircuit (Legal)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 820000

namespace Validation

private theorem first_unpack (w : Message) :
    (unpack w).1 = if leading w = w.length then 0 else leading w := by
  rcases decompose w with e|⟨t,e⟩
  · generalize leading w = n at *
    rw [e,unpack,read_all]
    simp [StackProgramUnary.ones]
  · generalize leading w = n at *
    rw [e,unpack_pack,pack_len]
    simp

private theorem rest_unpack (w : Message) : (unpack w).2 = VerifierInputField.after w := by
  rcases decompose w with e|⟨t,e⟩
  · unfold VerifierInputField.after
    generalize leading w = n at *
    rw [e,unpack,read_all,List.drop_eq_nil_of_le (by simp [StackProgramUnary.ones])]
    rfl
  · rw [e,unpack_pack,after_pack]

private theorem split_time {X : Type} {r : X → ℕ} {u v : X → Message} (F : Fits r u)
    (W : Computes r u v) :
    Computes r u (digits fun x => (unpack (v x)).1) ∧
      Computes r u (fun x => (unpack (v x)).2) := by
  have N := prefixLen F W
  have same := natEq F N (HonestImplementationBits.len F W)
  refine ⟨?_,(suffix F W).output (fun i => (rest_unpack _).symm)⟩
  apply (iteWord F same (number F 0) N).output
  intro i
  simp only [digits,first_unpack,apply_ite StackProgramUnary.ones]

def width (w : Message) := (unpack w).1
def count (w : Message) := (unpack (unpack w).2).1

def gate (w : Message) (i : Fin (count w)) :=
  peek (guess (count w) (unpack (unpack w).2).2 i)

theorem raw_eq (w : Message) : raw w = (width w,List.ofFn (gate w)) := by
  simp only [raw,CircuitFrames.steps,CircuitFrames.entries,List.map_ofFn,
    Function.comp_def,count,width]
  rfl

theorem flags {k : ℕ} (q : ℕ) (g : Fin k → RawStep) :
    Legal q (List.ofFn g) ↔
      List.ofFn (fun i => (g i).gate.valid q) = List.replicate k true := by
  rw [← List.ofFn_const,List.ofFn_inj,funext_iff]
  simp [Legal,List.mem_ofFn,FrontierCircuit.read_eq,FiniteGateSet.decodeStep,
    FiniteGateSet.Raw.valid]

theorem spelling {k : ℕ} (q : ℕ) (g : Fin k → RawStep) :
    describe q (List.ofFn g) = pack q (pack k
      ((List.finRange k).flatMap (fun i => GraphWire.frame (encodeStep (g i))))) := by
  rw [describe,serial,List.length_ofFn,chunk,List.ofFn_eq_map,List.flatMap_map]

theorem accepted (w : Message) :
    (decode w).isSome ↔
      describe (raw w).1 (raw w).2 = w ∧ Legal (raw w).1 (raw w).2 := by
  constructor
  · intro ok
    obtain ⟨P,e⟩ := Option.isSome_iff_exists.mp ok
    rw [decode_iff.mp e,Packet.code,raw_describe]
    exact ⟨rfl,P.legal⟩
  · rintro ⟨e,h⟩
    exact e ▸ (decode_describe_iff _ _).mpr h

theorem routine :
    Computes List.length id (fun w : Message => [(decode w).isSome]) := by
  have F : Fits List.length (id : Message → Message) := WordAlgorithmGrowth.self _
  have W := identity List.length (id : Message → Message)
  obtain ⟨Q,S⟩ := split_time F W
  obtain ⟨K,T⟩ := split_time F S
  have D := room F K
  have body := (WordAlgorithmPair.tail D).seq (T.restrict (fun i : Range count => i.1))
  have E := WordAlgorithmScan.field D body (index F K)
  have cells := WordAlgorithmTable.table F K
    (f := fun w i => GraphWire.frame (encodeStep (gate w i))) (wrap D (VerifierInputStep.encode D E))
  have rebuilt := WordAlgorithmPair.mk F Q (WordAlgorithmPair.mk F K cells)
  have tests := WordAlgorithmTable.bits F K
    (g := fun w i => (gate w i).gate.valid (width w))
    (VerifierInputStep.valid D E (lift F K Q))
  have ones := WordAlgorithmBit.uniformBits F K true
  apply (WordAlgorithmPredicate.and F (words F rebuilt W) (words F tests ones)).output
  intro w
  apply congrArg (fun b => [b])
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,accepted,raw_eq,spelling,flags]
  rfl

end Validation

theorem decode_time : Polynomial List.length id (fun w : Message => [(decode w).isSome]) :=
  (computes_iff _).mpr Validation.routine

theorem readCircuit_time :
    Polynomial List.length id (fun w : Message => [(readCircuit w).isSome]) := by
  simpa only [readCircuit_eq,Option.isSome_map] using decode_time

end OwfCommit.CanonicalCircuit
