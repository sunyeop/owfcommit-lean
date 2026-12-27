import OwfCommit.Circuits.Printing.Native
import OwfCommit.Circuits.Printing.Reader
import OwfCommit.Circuits.Uniform.StandardOnline

/-!
# Putting varying circuit widths under one public length bound

On malformed inputs the circuit on the common port is the identity.
If the input is valid, the active instructions are unchanged, including
their physical addresses. Extra trailing wires are spectators.
-/
namespace OwfCommit.PrintedCircuit.Static

open VerifierInputWalk (Steps)
open CHVStartupWirePadding (padWord padStep_raw)
open CanonicalCircuit (Packet decode decode_code decode_iff)
open CircuitFrames (unpack unpack_pack)
open WordAlgorithmSequence (serial)
open WordAlgorithmJoin (digits)
open WordAlgorithmCalc (Computes Fits)
open WordAlgorithmPredicate (Checks iteWord)
open WordAlgorithmFlush (fits_of_computes)
open GateStream (encodeStep rawStep)
open UniformTuringMachine (computes_iff)
open CircuitStandardControl (Query Operations bytes length Generated fit index)
open CircuitTMReverse (transduces_iff)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 270000

def extend (m : ℕ) (P : Packet) : Steps m :=
  if h : P.width ≤ m then
    move (Nat.add_sub_of_le h) (padWord (m-P.width) P.word)
  else []

def fill (m : ℕ) (s : Message) : Steps m :=
  match decode s with
  | some P => extend m P
  | none => []

theorem fill_code (m : ℕ) (P : Packet) :
    fill m P.code = extend m P := by rw [fill,decode_code]

theorem fill_bytes (m : ℕ) (s : Message) (h : s.length ≤ m) :
    (if (decode s).isSome then (unpack s).2 else [false]) =
      serial encodeStep ((fill m s).map rawStep) := by
  cases e : decode s with
  | none =>
    rw [fill,e]
    rfl
  | some P =>
    obtain rfl := decode_iff.mp e
    have b := P.size.trans h
    have t : P.width ≤ m := by omega
    rw [fill_code,extend,dite_eq_left t,move_raw]
    simp only [Packet.code,CanonicalCircuit.describe,unpack_pack,Option.isSome_some,
      ite_true,Packet.commands,padWord,List.map_map,Function.comp_def,padStep_raw]

variable (W : Writer) {q : ℕ → ℕ}

def online (q : ℕ → ℕ) : Operations q :=
  fun n x => fill (q n) (W.output (List.ofFn x))

theorem commands {X : Type} {r m : X → ℕ} {u v : X → Message}
    (F : Fits r u) (V : Computes r u v) (h : ∀ x, (v x).length ≤ m x) :
    VerifierInputList.Commands r u (fun x => (fill (m x) (v x)).map rawStep) := by
  have L := fits_of_computes V F
  have T := V.seq ((CanonicalCircuit.Validation.routine.restrict v).raise L)
  have J : Checks r u (fun x => (decode (v x)).isSome = true) :=
    T.output fun x => by simp
  have R := V.seq ((((computes_iff _).mp Reader.split.2).restrict v).raise L)
  exact (iteWord F J R (WordAlgorithmRelease.literal F [false])).output fun i =>
    fill_bytes _ _ (h i)

theorem generated {c k : ℕ} (h : ∀ u : Message, (W.output u).length ≤ c*(u.length+1)^k) :
    Generated (online W (fun n => c*(n+1)^k)) := by
  have H : Computes length bytes (fun i => W.output (bytes i)) :=
    (((computes_iff _).mp W.time).restrict bytes).raise fit
  have E := commands (m := fun i : Query => c*(length i+1)^k) fit H (fun i => by
    simpa only [bytes,List.length_ofFn,length] using h (bytes i))
  have V := WordAlgorithmPair.mk fit (WordAlgorithmMul.fuel fit index c k) E
  exact (transduces_iff _ _ _).mpr (WordAlgorithmRelease.machine V (fits_of_computes V fit))

end
end OwfCommit.PrintedCircuit.Static
