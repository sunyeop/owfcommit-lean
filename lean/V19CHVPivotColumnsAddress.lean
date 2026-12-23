import V19CHVPivotColumnsNative
import V19AdaptivePathRegister
import V19CHVStartupRouting

/-! Physical addresses for the surviving pivot coordinates use two padded
outcome slots. An abort after the prompt leaves the second slot unused. -/
namespace OwfCommit.V19CHVPivotColumnsAddress

open ClassicalInteraction NativeSenderOpening ProverInstruments RewindCircuit Matrix SimulatorCost
open V19CHVWireOracle V19CHVPivotColumnsNative
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable (C : Circuit) (live : Transcript → Bool) (j : ℕ) (q : Coordinate C) (row : Message)
  (cap : ℕ) (fits : ∀ j t c, (C.send j t c).outcomes ≤ 2^cap)

private def first (x : Fin (C.send j q.1 q.2).outcomes) : Fin (2^cap) :=
  Fin.castLE (fits j q.1 q.2) x

private def tail : (r : Option (Message × Coordinate C)) →
    (next C live j r).Path → List (Fin (2^cap))
  | none, _ => []
  | some (_,mid), a => [Fin.castLE (fits (j+1) mid.1 mid.2) a]

private theorem tail_length (r : Option (Message × Coordinate C)) (a : (next C live j r).Path) :
    (tail C live j cap fits r a).length ≤ 1 := by
  rcases r with _ | ⟨_,mid⟩ <;> simp [tail]

private theorem tail_injective (r : Option (Message × Coordinate C)) :
    Function.Injective (tail C live j cap fits r) := by
  rcases r with _ | ⟨_,mid⟩
  · intro a b _
    exact (Subsingleton.elim (α := Unit) a b)
  · intro a b h
    change [Fin.castLE (fits (j+1) mid.1 mid.2) a] = [Fin.castLE (fits (j+1) mid.1 mid.2) b] at h
    exact Fin.ext (congrArg (fun x : Fin (2^cap) => x.val) (List.cons.inj h).1)

private def pack (x : Chronological C live j q row) : V19AdaptivePathRegister.Record 2 cap :=
  ⟨first C j q cap fits x.1.1 ::
    tail C live j cap fits ((prompt C live j q row).report x.1.1) x.1.2,
    Nat.succ_le_succ (tail_length C live j cap fits _ _)⟩

variable (rankOne : ∀ j t c a, (C.send j t c).instrument.rank a ≤ 1)

include rankOne in
private theorem second_rank (r : Option (Message × Coordinate C)) (b : (next C live j r).Path) :
    (next C live j r).instrument.rank b ≤ 1 := by
  rcases r with _ | ⟨_,mid⟩
  · exact Nat.le_refl 1
  · exact rankOne (j+1) mid.1 mid.2 b

include rankOne in
private theorem pack_injective : Function.Injective (pack C live j q row cap fits) := by
  rintro ⟨⟨a,b⟩,i,k⟩ ⟨⟨a',b'⟩,i',k'⟩ eq
  have bytes := congrArg Subtype.val eq
  change (first C j q cap fits a :: tail C live j cap fits ((prompt C live j q row).report a) b) =
    (first C j q cap fits a' :: tail C live j cap fits ((prompt C live j q row).report a') b') at bytes
  have sameHead : a = a' := Fin.ext (congrArg (fun x : Fin (2^cap) => x.val) (List.cons.inj bytes).1)
  subst a'
  have sameTail : b = b' := tail_injective C live j cap fits ((prompt C live j q row).report a) (List.cons.inj bytes).2
  subst b'
  have sameFirst : i = i' := by
    apply Fin.ext
    have bound := rankOne j q.1 q.2 a
    have ib : i.val < (C.send j q.1 q.2).instrument.rank a := i.isLt
    have jb : i'.val < (C.send j q.1 q.2).instrument.rank a := i'.isLt
    omega
  subst i'
  have sameSecond : k = k' := by
    apply Fin.ext
    have h := second_rank C live j rankOne ((prompt C live j q row).report a) b
    have kb : k.val < (next C live j ((prompt C live j q row).report a)).instrument.rank b := k.isLt
    have lb : k'.val < (next C live j ((prompt C live j q row).report a)).instrument.rank b := k'.isLt
    omega
  subst k'
  rfl

/-- The binary address depends only on the two chronological outcomes.
It does not use the canonical enumeration of the continuation instrument. -/
def address : Chronological C live j q row ↪ Fin (2^V19AdaptivePathRegister.width 2 cap) :=
  (⟨pack C live j q row cap fits,pack_injective C live j q row cap fits rankOne⟩ : _ ↪ _).trans
    (V19AdaptivePathRegister.encode 2 cap)

section Retained

open V19HeavyWorkspaceSender

variable {w : ℕ} (memory : Layout C.memory w) (opening : Layout C.output w)
  (blank : Fin w)

/-- Retaining a private bank changes neither the fine-outcome count nor
the rank of a measured send. It needs no additional address bits. -/
def retainedAddress (q : Coordinate (circuit C memory opening blank)) :
    Chronological (circuit C memory opening blank) live j q row ↪
      Fin (2^V19AdaptivePathRegister.width 2 cap) :=
  address (circuit C memory opening blank) live j q row cap fits rankOne

end Retained

private abbrev registered (P : BitProtocol) (u : V19UniformSender.Program) (n : ℕ) :=
  V19UniformSender.interpreter.circuit P u n

theorem registered_fits (P : BitProtocol) (u : V19UniformSender.Program) (n s : ℕ)
    (t : Transcript) (c : Message) :
    ((registered P u n).send s t c).outcomes ≤ 2^u.gates.fuel n := by
  change 2^V19CHVStartupRouting.workBits u n s t c ≤ _
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.le_add_right _ _).trans (V19UniformSender.operation_size u n (.send n s t c))

theorem registered_single (P : BitProtocol) (u : V19UniformSender.Program) (n s : ℕ)
    (t : Transcript) (c : Message) (a : Fin ((registered P u n).send s t c).outcomes) :
    (((registered P u n).send s t c).instrument.rank a) ≤ 1 :=
  Nat.le_refl 1

def registeredAddress (P : BitProtocol) (u : V19UniformSender.Program) (n s : ℕ)
    (live : Transcript → Bool) (q : Coordinate (registered P u n)) (row : Message) :
    Chronological (registered P u n) live s q row ↪ Fin (2^V19AdaptivePathRegister.width 2 (u.gates.fuel n)) :=
  address (registered P u n) live s q row (u.gates.fuel n) (registered_fits P u n) (registered_single P u n)

open private OwfCommit.V19CHVStartupRouting.sendKraus_entry from V19CHVStartupRouting

/-- An actual registered word between its blank environmental column
and the specified measured outcome. -/
def sendWordSlice (u : V19UniformSender.Program) (n s : ℕ) (t : Transcript) (c : Message)
    (a : Fin (2^V19CHVStartupRouting.workBits u n s t c)) :
    Operator (V19UniformSender.memory u n) :=
  let m := V19UniformSender.width u n
  let e := V19CHVStartupRouting.workBits u n s t c
  Matrix.of fun i j => run (V19CHVStartupRouting.sendWord u n s t c)
    (V19CHVStartupWirePadding.pairBasis m e (i,a))
    (V19CHVStartupWirePadding.pairBasis m e (j,V19UniformInverter.zeroBasis e))

theorem sendWordSlice_kraus (P : BitProtocol) (u : V19UniformSender.Program) (n s : ℕ)
    (t : Transcript) (c : Message) (a : Fin ((registered P u n).send s t c).outcomes)
    (k : Fin (((registered P u n).send s t c).instrument.rank a)) :
    sendWordSlice u n s t c a = ((registered P u n).send s t c).instrument.kraus a k := by
  ext i l : 1
  exact (OwfCommit.V19CHVStartupRouting.sendKraus_entry P u n s t c i l a).symm

def chosenSendSlice (P : BitProtocol) (u : V19UniformSender.Program) (n s : ℕ) (live : Transcript → Bool) :
    (r : Option (Message × Coordinate (registered P u n))) →
    (next (registered P u n) live s r).Path → Operator (V19UniformSender.memory u n)
  | none, _ => 1
  | some (_,mid), a => sendWordSlice u n (s+1) mid.1 mid.2 a

private theorem chosenSendSlice_kraus (P : BitProtocol) (u : V19UniformSender.Program) (n s : ℕ)
    (live : Transcript → Bool) (r : Option (Message × Coordinate (registered P u n)))
    (a : (next (registered P u n) live s r).Path)
    (k : Fin ((next (registered P u n) live s r).instrument.rank a)) :
    chosenSendSlice P u n s live r a = nextOperator (registered P u n) live s r a k := by
  rcases r with _ | ⟨_,mid⟩
  · rfl
  · exact sendWordSlice_kraus P u n (s+1) mid.1 mid.2 a k

/-- The complete survivor column is the product of the concrete word
slices in protocol order, with no second gate on prompt abort. -/
theorem chronological_registered_words (P : BitProtocol) (u : V19UniformSender.Program) (n s : ℕ)
    (live : Transcript → Bool) (q : Coordinate (registered P u n)) (row : Message)
    (x : Chronological (registered P u n) live s q row) :
    chronologicalOperator (registered P u n) live s q row x =
      chosenSendSlice P u n s live ((prompt (registered P u n) live s q row).report x.1.1) x.1.2 *
        sendWordSlice u n s q.1 q.2 x.1.1 := by
  unfold chronologicalOperator
  rw [chosenSendSlice_kraus,sendWordSlice_kraus]

end
end OwfCommit.V19CHVPivotColumnsAddress
