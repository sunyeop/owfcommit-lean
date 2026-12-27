import OwfCommit.Arguments.Implementation.Dispatch

/-! Construct both finite tables. On every later send they emit the graph word and the updated frame. On other request tags they run the supplied finite table with its own clock. -/
namespace OwfCommit.ArgumentImplementationInstall

open ClassicalInteraction
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine Result)
open HonestImplementationBits (len)
open WordAlgorithmSum (numEq)
open NPRowCodec (encodeNat encodeTranscript)
open RoundInputCodeBinary (encoded number_of_repr)
open WordAlgorithmScan (wrap project scan)
open GraphWire (frame encodeVector)
open ArgumentImplementationFields ArgumentImplementationQuery
open OpeningLiveSend (graphQuery encode)
open SharedOpeningProgram (Hardware adaptive adaptivePhysical guarded)
open SharedOpening (report observe decodeReport reportFrame)
open WordAlgorithmTotal (output)
open VerifierInputReport (save)
open SenderMachine (memory width)
open GateArithmeticTable (room)
open ArgumentImplementationObserve (request native op gates answer)
open ArgumentImplementationDispatch (Outside marked compile)
open SharedOpeningProgram (guard_run_true guarded_false)
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

theorem guard_observe {M : Machine} {n : ℕ} {v w : Word} (runs : Outputs M n v w) :
    (observe (guarded M) n (true::v)).val = w := by
  obtain ⟨a,h,rfl⟩ := runs
  have step := SharedOpeningProgram.guard_run_true M.program (M.fuel n) v
  rw [show M.program.run (M.fuel n) v = some a from h,Option.map_some] at step
  have le : M.fuel n+1 ≤ (guarded M).fuel n := by
    simp only [guarded,Machine.fuel,Nat.add_mul,one_mul]
    exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by omega)) _
  have eq : (guarded M).run n (true::v) = some (Result.prepend none a) :=
    (guarded M).program.run_more_fuel step le
  unfold observe
  split <;> simp_all [Result.prepend]

theorem eval_output {M : Machine} {n : ℕ} {v w : Word} (h : Outputs M n v w) :
    output (M.run n v) = w := by
  obtain ⟨a,h,rfl⟩ := h
  rw [h]
  rfl

theorem label_length {q : ℕ} (i : Fin (2^q)) : (encodeNat i.val).length ≤ 2*q+1 := by
  have le : Nat.clog 2 (i.val+1) ≤ q := Nat.clog_le_of_le_pow i.isLt
  rw [NPRowCodec.encodeNat_length]
  omega

variable (H : Hardware) (L : ℕ → ℕ)

structure Call where
  n : ℕ
  j : ℕ
  t : Transcript
  f : Saved
  fits : (request H n (j+1) t f).length ≤ L n

namespace Call

variable {H L} (a : Call H L)

def bytes := request H a.n (a.j+1) a.t a.f

abbrev outcome := Fin (2^(op H a.n a.t a.f).1.env)

def code := gates H a.n a.t a.f

theorem roomFor (size : Poly id L) : Fits (@n H L) bytes :=
  (size.restrict (@n H L)).mono fun x => x.fits

theorem generated (size : Poly id L) : Computes (@n H L) bytes code :=
  ArgumentImplementationObserve.program H (roomFor size) (identity _ bytes)

end Call

structure Readback extends Call H L where
  label : toCall.outcome

namespace Readback

variable {H L} (a : Readback H L)

def bytes := a.toCall.bytes ++ encodeNat a.label.val

def result := answer H a.n a.t a.f a.label

theorem roomFor (size : Poly id L) : Fits (fun a : Readback H L => a.n) bytes := by
  let n := fun a : Readback H L => a.n
  apply (((size.restrict n).add ((const _ 2).mul ((self n).fuel H.gates))).add (const _ 1)).mono
  intro a
  have bd := SharedOpeningProgram.adaptivePhysical_size H a.n (memory H a.n) (native H a.n a.t a.f)
  have env : (op H a.n a.t a.f).1.env ≤ H.gates.fuel a.n := (Nat.le_add_right _ _).trans bd
  have addr := label_length a.label
  have len : a.toCall.bytes.length ≤ L a.n := a.fits
  simp only [bytes,List.length_append,n]
  omega

theorem generated (size : Poly id L) :
    Computes (fun a : Readback H L => a.n) bytes result :=
  ArgumentImplementationObserve.observer (X := Readback H L) (u := bytes) (r := fun a => a.n)
    (f := fun a => a.f) (t := fun a => a.t)
    (n := fun a => a.n) (j := fun a => a.j+1) H (i := fun a => a.label)
    (roomFor size) (identity _ bytes)

end Readback

def cap (B : Hardware) (n : ℕ) := L n + 2*B.gates.fuel n + 1

/-- Equality of emitted data suffices even when the original program timed out.
In particular the observer always runs with its own original guard and clock. -/
structure Tables (B U : Hardware) (write : Call H L → Word) : Prop where
  live : ∀ a : Call H L, output (U.gates.run a.n a.bytes) = write a
  observeLive : ∀ a : Readback H L,
    (observe (guarded U.observer) a.n (true::a.bytes)).val = a.result
  gate : ∀ n v, Outside n v → v.length ≤ L n →
    output (U.gates.run n v) = output (B.gates.run n v)
  other : ∀ n v, Outside n v → v.length ≤ cap L B n →
    (observe (guarded U.observer) n (true::v)).val =
      (observe (guarded B.observer) n (true::v)).val

theorem installWith (B : Hardware) (size : Poly id L) {write : Call H L → Word}
    (program : Computes (@Call.n H L) Call.bytes write) : ∃ U, Tables H L B U write := by
  have bound : Poly id (cap L B) :=
    (size.add ((const _ 2).mul ((self id).fuel B.gates))).add (const _ 1)
  have l (a : Call H L) : a.bytes.take 4 = ArgumentImplementationDispatch.mark := by
    simpa only [Call.bytes,List.append_nil] using marked H a.n a.j a.t a.f []
  have r (a : Readback H L) : a.bytes.take 4 = ArgumentImplementationDispatch.mark :=
    marked H a.n a.j a.t a.f (encodeNat a.label.val)
  obtain ⟨g,live,gate⟩ := compile size (Call.roomFor size) l program B.gates false
  obtain ⟨o,read,obs⟩ := compile bound (Readback.roomFor size) r (Readback.generated size) B.observer true
  exact ⟨⟨g,o⟩,fun a => eval_output (live a),fun a => guard_observe (read a),
    fun n v h le => eval_output (gate n v h le),fun n v h le => guard_observe (obs n v h le)⟩

abbrev Installed (B U : Hardware) := Tables H L B U Call.code

theorem install (B : Hardware) (size : Poly id L) : ∃ U, Installed H L B U :=
  installWith H L B size (Call.generated size)

end OwfCommit.ArgumentImplementationInstall
