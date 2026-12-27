import OwfCommit.Circuits.GateLists.Packet

/-!
# A public clock for complete, potentially overlong, inputs

The public size can be encoded in the middle of a message. A bounded
implementation must *reject* oversized requests even if it never reaches
that field. We first prove totality on the sum of the public size and
the actual length. Reclocking retains the prescribed result whenever the
new clock halts. All admissible inputs are guaranteed to halt. On the other
inputs this gives either the prescribed failure code or a timeout.
-/
namespace OwfCommit.CircuitModel

open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits)
open WordAlgorithmFlush (fits_of_computes)
open UniformWordMachine (Machine)
open StackProgramCompose (Outputs)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {X : Type} {s : X → ℕ} {u v : X → Message}

def fullSize (s : X → ℕ) (u : X → Message) (x : X) := s x + (u x).length

theorem full_input (s : X → ℕ) (u : X → Message) : Fits (fullSize s u) u :=
  (self _).mono fun _ => Nat.le_add_left ..

theorem full_parameter (s : X → ℕ) (u : X → Message) : Poly (fullSize s u) s :=
  (self _).mono fun _ => Nat.le_add_right ..

structure Metered (s : X → ℕ) (u v : X → Message) (limit : ℕ → ℕ) (M : Machine) : Prop where
  correct : ∀ x a, M.run (s x) (u x) = some a → a.output = v x
  fits : ∀ x, (u x).length ≤ limit (s x) → Outputs M (s x) (u x) (v x)

theorem metered {limit : ℕ → ℕ} (growth : Poly id limit)
    (C : Computes (fullSize s u) u v) : ∃ M, Metered s u v limit M := by
  obtain ⟨A,hA⟩ := WordAlgorithmRelease.machine C (fits_of_computes C (full_input s u))
  obtain ⟨c,k,room⟩ := ((self id).add growth).fuel A
  let M : Machine := ⟨A.program,c,k⟩
  refine ⟨M,?_,?_⟩
  · intro x a h
    obtain ⟨b,ok,out⟩ := hA x
    have eq : some a = some b :=
      (A.program.run_more_fuel (larger := max (M.fuel (s x)) (A.fuel (fullSize s u x))) h
        (le_max_left ..)).symm.trans
      (A.program.run_more_fuel ok (le_max_right ..))
    exact (congrArg UniformWordMachine.Result.output (Option.some.inj eq)).trans out
  · intro x len
    obtain ⟨a,ok,out⟩ := hA x
    have le : fullSize s u x ≤ s x + limit (s x) := Nat.add_le_add_left len _
    exact ⟨a,A.program.run_more_fuel ok ((StackProgramCompose.monotone A le).trans (room _)),out⟩

/-- The same controller computations are used by graph provers, bit
senders and verifiers. They can be composed with any encoded input. -/
def ClassicalMap (f : ℕ → Message → Message) : Prop :=
  ∀ {Y : Type} {r n : Y → ℕ} {a w : Y → Message},
    Fits r a → Computes r a (digits n) → Computes r a w →
    Computes r a (fun y => f (n y) (w y))

theorem ClassicalMap.bounded {f : ℕ → Message → Message} (h : ClassicalMap f)
    {limit : ℕ → ℕ} (growth : Poly id limit) :
    ∃ M : Machine, ∀ n (w : Message), w.length ≤ limit n →
      Outputs M n (WordAlgorithmPair.pack n w) (f n w) := by
  let Y := {x : ℕ × Message // x.2.length ≤ limit x.1}
  let n := fun x : Y => x.val.1
  let w := fun x : Y => x.val.2
  have F : Fits n (WordAlgorithmPair.pair n w) :=
    WordAlgorithmPair.bounded (self _) ((growth.restrict n).mono (fun x => x.property))
  have run := h F (WordAlgorithmPair.head F) (WordAlgorithmPair.tail F)
  obtain ⟨A,hA⟩ := WordAlgorithmRelease.machine run (fits_of_computes run F)
  exact ⟨A,fun i v le => hA ⟨(i,v),le⟩⟩

namespace Network
variable (B : Network)

theorem read_map : ClassicalMap B.denote.read := by
  intro Y r n a w F N W
  exact WordAlgorithmSlice.take F (B.reader.value_computes F N
    (GateArithmeticPacket.cat F (WordAlgorithmRelease.literal F [true]) W))
    (B.reader.limit_computes F N)

theorem read_take (n : ℕ) (w : Message) :
    B.denote.read n (w.take (B.reader.limit n)) = B.denote.read n w := by
  have same : (true :: w.take (B.reader.limit n)).take (B.reader.limit n) =
      (true :: w).take (B.reader.limit n) := by
    cases B.reader.limit n <;> simp [List.take_take]
  simp only [denote,CircuitBoolean.Clock.value,B.reader.run_agree n same]

end Network
end OwfCommit.CircuitModel
