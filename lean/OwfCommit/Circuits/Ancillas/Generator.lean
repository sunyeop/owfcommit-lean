import OwfCommit.Circuits.Ancillas.Base

/-!
# A uniform generator for a call with fresh work qubits

The deferred gate packet is unchanged. The loader retains the first q
qubits and prepares the entire suffix in zero. The observer receives
the w work outcomes and s recorded bits, in that order. The two clean
scratch bits of the deferral compiler are removed before observation.
-/
namespace OwfCommit.FreshAncilla

open CircuitDefer (Program compile packet Uniform Queries Observer Layout)
open CircuitModel (Port call physical Interface Network machine)
open GateStream (encode decode_size decode_encode)
open WordAlgorithmCalc (Fits)
open WordAlgorithmGrowth (Poly)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmJoin (size)
open StackProgramCompose (Outputs)
open SharedOpeningProgram (Hardware guarded)
open UniformWordMachine (Machine)
open CircuitSimulatorMask (Access)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open private OwfCommit.SharedOpeningProgram.fromBlock from OwfCommit.Model.SharedOpeningProgram
open private OwfCommit.CircuitDefer.strip from OwfCommit.Circuits.Control.DeferGenerator

section Loader
variable {q w s : ℕ} (A : Program (q+w) s)

private theorem fit : q ≤ (packet A).qubits := by
  change q ≤ q+w+s+2
  omega

private theorem from_packet :
    OwfCommit.SharedOpeningProgram.fromBlock q (packet A) (fit A) = native A := by
  let block (m : ℕ) (dim : 2^(q+w+s+2) = 2^q*2^m) :
      SharedOpening.Word (2^q) (2^q) :=
    ⟨m,⟨fun i => finProdFinEquiv (i,0),
      fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)⟩,dim ▸ compile A⟩
  have eq (m : ℕ) (he : m = w+s+2) (dim : 2^(q+w+s+2) = 2^q*2^m) :
      block m dim = native A := by
    subst m
    rfl
  exact eq (q+w+s+2-q) (by omega) (by rw [show q+w+s+2-q = w+s+2 by omega,volume])

theorem call_packet (Q : ℕ) (room : (packet A).size ≤ Q) :
    call Q (2^q) (some (encode (packet A))) = some (port A) := by
  let convert (m : ℕ) (d : 2^m = 2^q) (h : m ≤ (packet A).qubits) :=
    (d ▸ physical (OwfCommit.SharedOpeningProgram.fromBlock m (packet A) h) : Port (2^q))
  have converted (m : ℕ) (eq : m = q) (d : 2^m = 2^q) (h : m ≤ (packet A).qubits) :
      convert m d h = port A := by
    subst m
    unfold convert
    rw [from_packet]
    rfl
  simp only [call,Option.bind_eq_bind,Option.bind_some,decode_encode,Nat.clog_pow _ _ Nat.one_lt_two,
    dite_true,dite_eq_left (fit A),dite_eq_left room,CircuitModel.install_eq]
  exact congrArg some (converted _ (Nat.clog_pow _ _ Nat.one_lt_two) _ _)

end Loader

variable {X : Type} {r q w s : X → ℕ} {u : X → Message}
    {A : ∀ x, Program (q x+w x) (s x)} {out : ∀ x, Bits (w x+s x) → Message}

/-- The work width is bounded by the total data width printed by the
source. No separate generator for the split into q and w is needed. -/
theorem observed_size (U : Uniform r u A) (h : Fits r u) :
    Poly r (fun x => w x+s x) :=
  ((size h U.data).mono (fun x => Nat.le_add_left (w x) (q x))).add (size h U.records)

theorem reader (U : Uniform r u A) (h : Fits r u) (D : Observer r u out) :
    ∃ O : Machine, ∀ x, ∀ b : Bits (w x+s x),
      Outputs O (r x) (u x ++ List.ofFn b ++ [false,false]) (out x b) := by
  let Y := Queries (fun x => w x+s x)
  have F : Fits (fun i : Y => r i.1) (fun i => u i.1 ++ List.ofFn i.2) := by
    apply ((Poly.add h (observed_size U h)).restrict (fun i : Y => i.1)).mono
    intro i
    simp
  obtain ⟨O,writes⟩ := WordAlgorithmRelease.machine
    ((OwfCommit.CircuitDefer.strip F).seq D) (fits_of_computes D F)
  exact ⟨O,fun x b => writes ⟨x,b⟩⟩

structure Implements (r : X → ℕ) (u : X → Message) (A : ∀ x, Program (q x+w x) (s x))
    (out : ∀ x, Bits (w x+s x) → Message) (I : Interface) : Prop where
  load : ∀ x, I.load (r x) (2^q x) (u x) = some (port (A x))
  read : ∀ x, ∀ b : Bits (w x+s x),
    I.read (r x) (u x ++ List.ofFn b ++ [false,false]) = out x b

theorem installed (P : Hardware)
    (writes : ∀ x, Outputs P.gates (r x) (u x) (encode (packet (A x))))
    (reads : ∀ x, ∀ b : Bits (w x+s x),
      Outputs P.observer (r x) (u x ++ List.ofFn b ++ [false,false]) (out x b)) :
    Implements r u A out (machine P) := by
  constructor
  · intro x
    obtain ⟨a,ran,ans⟩ := writes x
    have eq : CircuitModel.emitted P (r x) (u x) = some (encode (packet (A x))) := by
      rw [CircuitModel.emitted,ran,Option.map_some,ans]
    let Q := (encode (packet (A x))).length
    have bound : ∀ v, CircuitModel.emitted P (r x) (u x) = some v → v.length ≤ Q := by
      intro v e
      rw [eq] at e
      cases e
      exact le_rfl
    rw [← CircuitModel.call_machine P _ _ _ Q bound,eq]
    exact call_packet (A x) _ (decode_size (decode_encode _))
  · intro x b
    obtain ⟨a,ran,ans⟩ := reads x b
    have enough : P.observer.fuel (r x) ≤ (guarded P.observer).fuel (r x) - 1 := by
      simp only [guarded,Machine.fuel,Nat.add_mul,one_mul]
      have pos : 0 < (r x + 1)^P.observer.degree := by positivity
      omega
    have more := P.observer.program.run_more_fuel ran enough
    rw [CircuitModel.machine_read,more,Option.map_some,Option.getD_some,ans]

/-- The same hardware serves every query. Both realizations use the
same packet, the same observer, and the same retained width. -/
structure Compiled (r : X → ℕ) (u : X → Message) (A : ∀ x, Program (q x+w x) (s x))
    (out : ∀ x, Bits (w x+s x) → Message) (P : Hardware) : Prop where
  writes : ∀ x, Outputs P.gates (r x) (u x) (encode (packet (A x)))
  layout : ∀ x, Layout (A x) ((Network.ofHardware P).gates.limit (r x))
  enables : Access r u (fun x => (layout x).fixed)
  stack : Implements r u A out (machine P)
  network : Implements r u A out (Network.ofHardware P).denote
  polynomial : Poly id (Network.ofHardware P).budget

theorem compile_uniform (U : Uniform r u A) (h : Fits r u) (D : Observer r u out) :
    ∃ P : Hardware, Compiled r u A out P := by
  obtain ⟨M,writes⟩ := WordAlgorithmRelease.machine (U.bytes h) (fits_of_computes (U.bytes h) h)
  obtain ⟨O,reads⟩ := reader U h D
  let P : Hardware := ⟨M,O⟩
  have good : Implements r u A out (machine P) := installed P writes reads
  have layout (x) : Layout (A x) ((Network.ofHardware P).gates.limit (r x)) := by
    apply Layout.of_size
    apply (decode_size (decode_encode _)).trans
    obtain ⟨a,ran,ans⟩ := writes x
    have bounds := M.run_bounds ran
    rw [← ans,Network.ofHardware,CircuitBoolean.Clock.compile_limit]
    exact bounds.1.trans bounds.2
  exact ⟨P,writes,layout,U.padded h layout,good,by rw [Network.hardware_eq]; exact good,
    (Network.ofHardware P).polynomial⟩

end OwfCommit.FreshAncilla
