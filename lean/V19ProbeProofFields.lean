import V19ProbeProofCompute

/-! The serial value uses fixed-width big-endian bits. All history and
label fields use their actual lengths, including zero-length fields. -/
namespace OwfCommit.V19ProbeProofFields
open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofPacket (cat)
open V19RoutineProofSum (logTwo numEq)
open V19RoutineProofPredicate (Checks natLt iteWord)
open V19EmitProofCoin V19EmitProofBudget V19EmitProofMark V19ProbeProofPredicate
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open private OwfCommit.V19NPRowCodec.natBits OwfCommit.V19NPRowCodec.natBits_length from V19NPRowCodec

def serial (k : ℕ) (i : Fin (2^k)) := OwfCommit.V19NPRowCodec.natBits k i.val

@[simp] theorem serial_length (k : ℕ) (i : Fin (2^k)) : (serial k i).length = k :=
  OwfCommit.V19NPRowCodec.natBits_length ..

theorem serial_value (k : ℕ) (i : Fin (2^k)) : V19RankProofDivide.value (serial k i) = i.val :=
  V19RoundProofBinary.little k i.val i.isLt

theorem serial_injective (k : ℕ) : Function.Injective (serial k) := by
  intro i j eq
  apply Fin.ext
  rw [← serial_value k i,eq,serial_value]

def gridPacket (c : Coin) (k : ℕ) {n : ℕ} (h : Bits n) (z : Fin (2^k) × Bool) : Word :=
  pack c.total (pack c.flips (pack (2^k)
    (joinWords (List.ofFn h) (joinWords (serial k z.1) [z.2]))))

def projectPacket (c : Coin) {w : ℕ} (y : Bits (w+1)) (h : Bits w)
    (t : c.Ticket) (b : Bool) : Word :=
  pack c.total (pack c.flips (joinWords (List.ofFn y)
    (joinWords (List.ofFn h) (joinWords (serial c.bits (c.rank t)) [b]))))

def twistPacket {w : ℕ} (y : Bits (w+1)) (h : Bits w) (b : Bool) : Word :=
  joinWords (List.ofFn y) (joinWords (List.ofFn h) [b])

section
variable {X : Type} {r k n w : X → ℕ} {u v s : X → Word} {c : X → Coin}

theorem fields (input : Fits r u) (A : Computes r u (fun x => pack (n x) (v x))) :
    Computes r u (digits n) ∧ Computes r u v := by
  have h : Fits r (pair n v) := fits_of_computes A input
  exact ⟨A.seq (V19RoutineProofPair.head h),A.seq (V19RoutineProofPair.tail h)⟩

theorem words (input : Fits r u) (A : Computes r u (fun x => joinWords (v x) (s x))) :
    Computes r u v ∧ Computes r u s := by
  obtain ⟨a,b⟩ := V19RoutineProofSlice.split (fits_of_computes A input)
  exact ⟨A.seq a,A.seq b⟩

theorem unpack {i : ∀ x, Fin (2^k x)} (input : Fits r u)
    (I : Computes r u (fun x => serial (k x) (i x)))
    (small : Poly r (fun x => 2^k x)) :
    Computes r u (digits fun x => (i x).val) := by
  have bound : Poly r (fun x => V19RankProofDivide.value (serial (k x) (i x))) :=
    small.mono (fun x => (serial_value _ _).le.trans (i x).isLt.le)
  exact numEq (V19RoundProofBinary.decode input I bound) (fun x => serial_value _ _)

theorem gridControl {h : ∀ x, Bits (n x)} {z : ∀ x, Fin (2^k x) × Bool}
    (input : Fits r u)
    (A : Computes r u (fun x => gridPacket (c x) (k x) (h x) (z x))) :
    Computes r u (fun x => [testSign (c x) (2^k x) (h x) (z x)]) := by
  unfold gridPacket at A
  obtain ⟨D,a⟩ := fields input A
  obtain ⟨F,b⟩ := fields input a
  obtain ⟨M,l⟩ := fields input b
  obtain ⟨H,t⟩ := words input l
  obtain ⟨I,B⟩ := words input t
  exact V19ProbeProofCompute.record (c := c) (z := z) input D F H M (unpack input I (size input M)) B

variable {y : ∀ x, Bits (w x+1)} {h : ∀ x, Bits (w x)} {b : X → Bool}

theorem projectControl {t : ∀ x, (c x).Ticket} (input : Fits r u)
    (A : Computes r u (fun x => projectPacket (c x) (y x) (h x) (t x) (b x))) :
    Computes r u (fun x => [reject (c x) (y x) (h x) (t x) (b x)]) := by
  unfold projectPacket at A
  obtain ⟨D,p⟩ := fields input A
  obtain ⟨F,q⟩ := fields input p
  obtain ⟨Y,s⟩ := words input q
  obtain ⟨H,e⟩ := words input s
  obtain ⟨I,B⟩ := words input e
  have slots := (V19ProbeProofCompute.ticketBits (c := c) input D).2
  exact V19ProbeProofCompute.reflected (c := c) (t := t) input D F Y H
    (unpack input I (size input slots)) B

theorem twistControl (input : Fits r u)
    (A : Computes r u (fun x => twistPacket (y x) (h x) (b x))) :
    Computes r u (fun x => [twist (y x) (h x) (b x)]) := by
  unfold twistPacket at A
  obtain ⟨Y,s⟩ := words input A
  obtain ⟨H,B⟩ := words input s
  exact V19ProbeProofCompute.twisted input Y H B

end
end OwfCommit.V19ProbeProofFields
