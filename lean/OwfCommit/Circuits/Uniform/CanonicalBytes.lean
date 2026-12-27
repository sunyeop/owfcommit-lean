import OwfCommit.Circuits.Uniform.CanonicalBytesPrefix
import OwfCommit.Circuits.Uniform.CanonicalBytesValidation

/-!
# Unary TM0 tapes and families of Cslib circuits

An admissible tape function has one polynomial-time generator and passes
the native circuit reader and the two port checks at every length.
Such functions are in bijection with canonical families. Executing the
native reader gives the entire answer distribution of the same family.
-/
namespace OwfCommit.CanonicalCircuit

open Cslib.Quantum (Circuit inputState)
open UniformTuringMachine (Polynomial computes_iff)
open CircuitFrames (unpack)
open WordAlgorithmPair (pack)
open WordAlgorithmPredicate (natLt)
open WordAlgorithmCalc (Fits identity)
open WordAlgorithmFlush (fits_of_computes)
open HonestImplementationBits (both)
open FrontierCircuit (program)
open GateStream (rawStep)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 770000

variable {d : ℕ → ℕ} {w : ℕ → Message}

/-- Two external port checks after the strict placed-gate parse. -/
def Usable (w : Message) (m n : ℕ) : Prop :=
  ∃ C : Σ q, Circuit q, readCircuit w = some C ∧ m ≤ C.1 ∧ n ≤ C.1

def Admissible (d : ℕ → ℕ) (w : ℕ → Message) : Prop :=
  Polynomial id (fun n => List.replicate n true) w ∧ ∀ n, Usable (w n) (d n) n

def execute {m : ℕ} (w : Message) (n : ℕ) (x : Bits m) : Option (PMF (Bits n)) :=
  (readCircuit w).bind fun C =>
    if h : m ≤ C.1 ∧ n ≤ C.1 then
      some ((Circuit.measure C.2 (inputState C.1 (List.ofFn x))).map
        fun y i => y (Fin.castLE h.2 i))
    else none

theorem execute_iff {m : ℕ} (w : Message) (n : ℕ) (x : Bits m) :
    (execute w n x).isSome ↔ Usable w m n := by
  unfold execute Usable
  cases readCircuit w with
  | none => simp
  | some C =>
    by_cases h : m ≤ C.1 ∧ n ≤ C.1 <;> simp [h]

namespace Family

variable (A : Family d)

def packet (n : ℕ) : Packet := ⟨A.width n,A.steps n⟩

def serialized (n : ℕ) : Message := describe (A.width n) (A.commands n)

theorem packet_code (n : ℕ) : (A.packet n).code = A.serialized n := by
  change describe (A.width n) ((A.steps n).map rawStep) = _
  rw [A.encode]
  rfl

theorem serialized_uniform :
    Polynomial id (fun n => List.replicate n true) A.serialized := A.uniform

theorem decode_serialized (n : ℕ) : decode (A.serialized n) = some (A.packet n) :=
  decode_describe _ _ (A.valid n)

theorem readCircuit_serialized (n : ℕ) :
    readCircuit (A.serialized n) = some ⟨A.width n,A.circuit n⟩ := by
  rw [readCircuit_eq,A.decode_serialized,Option.map_some]
  change some (⟨A.width n,program (A.width n) ((A.steps n).map rawStep)⟩ : Σ q, Circuit q) = _
  rw [A.encode]
  rfl

theorem serialized_size (n : ℕ) :
    A.width n + (A.circuit n).length + 2 ≤ (A.serialized n).length := by
  have h := decode_size (A.decode_serialized n)
  rw [Packet.length] at h
  change A.width n + ((A.steps n).map rawStep).length + 2 ≤ _ at h
  rw [A.encode] at h
  rw [A.length]
  exact h

theorem admissible : Admissible d A.serialized :=
  ⟨A.uniform,fun n => ⟨_,A.readCircuit_serialized n,A.receives n,A.returns n⟩⟩

theorem execute_serialized (n : ℕ) (x : Bits (d n)) :
    execute (A.serialized n) n x = some (A.answers n x) := by
  rw [execute,A.readCircuit_serialized,Option.bind_some]
  rw [dite_eq_left (And.intro (A.receives n) (A.returns n))]
  rfl

theorem same_circuit {e : ℕ → ℕ} (B : Family e) {i j : ℕ}
    (h : A.serialized i = B.serialized j) :
    (⟨A.width i,A.circuit i⟩ : Σ q, Circuit q) = ⟨B.width j,B.circuit j⟩ := by
  have g := A.readCircuit_serialized i
  rw [h,B.readCircuit_serialized] at g
  exact (Option.some.inj g).symm

theorem serialized_injective : Function.Injective (Family.serialized (d := d)) := by
  intro A B eq
  have both (n : ℕ) : A.width n = B.width n ∧ A.commands n = B.commands n :=
    describe_eq_iff.mp (congrFun eq n)
  have W := funext fun n => (both n).1
  have G := funext fun n => (both n).2
  cases A
  cases B
  cases W
  cases G
  rfl

end Family

theorem Admissible.fields (h : Admissible d w) (n : ℕ) :
    (candidate (w n)).code = w n ∧
    d n ≤ (candidate (w n)).width ∧ n ≤ (candidate (w n)).width := by
  obtain ⟨C,ok,room⟩ := h.2 n
  obtain ⟨P,e,rfl⟩ := readCircuit_iff.mp ok
  rw [e,candidate_code]
  exact ⟨rfl,room⟩

/-- Recover the family from the tape alone. Every field is read by a
specific parser and the hypotheses are used only to establish proofs. -/
def ofBytes (d : ℕ → ℕ) (w : ℕ → Message) (h : Admissible d w) : Family d where
  width n := (candidate (w n)).width
  commands n := (candidate (w n)).commands
  valid n := (candidate (w n)).legal
  receives n := (h.fields n).2.1
  returns n := (h.fields n).2.2
  uniform := by
    change Polynomial id (fun n => List.replicate n true) (fun n => (candidate (w n)).code)
    rw [show (fun n => (candidate (w n)).code) = w from funext fun n => (h.fields n).1]
    exact h.1

theorem serialized_ofBytes (h : Admissible d w) : (ofBytes d w h).serialized = w :=
  funext fun n => (h.fields n).1

theorem ofBytes_serialized (A : Family d) : ofBytes d A.serialized A.admissible = A :=
  Family.serialized_injective (serialized_ofBytes _)

def bytesEquiv (d : ℕ → ℕ) : Family d ≃ {w : ℕ → Message // Admissible d w} where
  toFun A := ⟨A.serialized,A.admissible⟩
  invFun w := ofBytes d w.1 w.2
  left_inv := ofBytes_serialized
  right_inv w := Subtype.ext (serialized_ofBytes w.2)

theorem bytes_iff (d : ℕ → ℕ) (w : ℕ → Message) :
    Admissible d w ↔ ∃! A : Family d, A.serialized = w := by
  constructor
  · intro h
    exact ⟨ofBytes d w h,serialized_ofBytes h,fun _ eq =>
      Family.serialized_injective (eq.trans (serialized_ofBytes h).symm)⟩
  · rintro ⟨A,rfl,_⟩
    exact A.admissible

theorem execute_ofBytes (h : Admissible d w) (n : ℕ) (x : Bits (d n)) :
    execute (w n) n x = some ((ofBytes d w h).answers n x) := by
  simpa only [serialized_ofBytes h] using (ofBytes d w h).execute_serialized n x

theorem usable_iff (w : Message) (m n : ℕ) :
    Usable w m n ↔ (decode w).isSome ∧ m ≤ (unpack w).1 ∧ n ≤ (unpack w).1 := by
  have width (P : Packet) : (unpack P.code).1 = P.width := by
    simp [Packet.code,describe]
  constructor
  · rintro ⟨C,ok,room⟩
    obtain ⟨P,e,rfl⟩ := readCircuit_iff.mp ok
    rw [e,decode_code,width]
    exact ⟨rfl,room⟩
  · rintro ⟨ok,room⟩
    obtain ⟨P,e⟩ := Option.isSome_iff_exists.mp ok
    have eq := decode_iff.mp e
    rw [eq,width] at room
    exact ⟨P.placed,readCircuit_iff.mpr ⟨P,eq,rfl⟩,room⟩

/-- Both requested port widths are unary fields preceding the circuit tape. -/
def portCheck (s : Message) : Bool :=
  let m := unpack s
  let n := unpack m.2
  let q := (unpack n.2).1
  (decode n.2).isSome && (decide (¬ q < m.1) && decide (¬ q < n.1))

theorem portCheck_iff (w : Message) (m n : ℕ) :
    portCheck (pack m (pack n w)) = true ↔ Usable w m n := by
  simp [portCheck,usable_iff]

open private OwfCommit.CanonicalCircuit.Validation.split_time from OwfCommit.Circuits.Uniform.CanonicalBytesValidation

theorem portCheck_time : Polynomial List.length id (fun s : Message => [portCheck s]) := by
  apply (computes_iff _).mpr
  have F : Fits List.length (id : Message → Message) := WordAlgorithmGrowth.self _
  have W := identity List.length (id : Message → Message)
  obtain ⟨M,T⟩ := OwfCommit.CanonicalCircuit.Validation.split_time F W
  obtain ⟨N,Y⟩ := OwfCommit.CanonicalCircuit.Validation.split_time F T
  obtain ⟨Q,_⟩ := OwfCommit.CanonicalCircuit.Validation.split_time F Y
  have valid := Y.seq ((Validation.routine.restrict
    (fun s : Message => (unpack (unpack s).2).2)).raise (fits_of_computes Y F))
  exact both F valid (both F (WordAlgorithmPredicate.not F (natLt F Q M))
    (WordAlgorithmPredicate.not F (natLt F Q N)))

theorem checked_bytes_iff (d : ℕ → ℕ) (w : ℕ → Message) :
    (Polynomial id (fun n => List.replicate n true) w ∧
      ∀ n, portCheck (pack (d n) (pack n (w n))) = true) ↔
      ∃! A : Family d, A.serialized = w := by
  simp only [portCheck_iff,← bytes_iff,Admissible]

end
end OwfCommit.CanonicalCircuit
