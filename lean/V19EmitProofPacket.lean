import V19EmitProofPhase
import V19EmitProofLabels

/-! Phase inputs as literal and addressed bit lists. The fixed unary
prefixes are data of the physical word, while replies, coin labels and
probe histories are read coherently. -/
namespace OwfCommit.V19EmitProofPacket

open V19ProbeProofLoad (Address)
open V19ProbeProofFields (gridPacket projectPacket twistPacket)
open V19ProbeProofEndpoint (Paired Suite)
open V19StackProofCode (Word)
open V19StackProofUnary (ones)
open V19EmitProofCoin
open V19EmitProofLabels
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000

abbrev Packet (d : ℕ) := List (Address d)
variable {d m n w : ℕ}

def values (p : Packet d) (x : Bits d) := p.map fun a => V19ProbeProofLoad.read a x

theorem actual (p : Packet d) (x : Bits d) :
    V19ProbeProofLoad.packet p.get x = values p x := by
  rw [V19ProbeProofLoad.packet,values]
  exact (List.map_ofFn (f := p.get) (g := fun a => V19ProbeProofLoad.read a x)).symm.trans (by rw [List.ofFn_get])

def literals (u : Word) : Packet d := u.map Sum.inl

def fetch (f : Fin n → Address d) := List.ofFn f

def field (f : Fin n → Fin d) : Packet d := fetch (fun i => Sum.inr (f i))

def pack (n : ℕ) (t : Packet d) := literals (ones n) ++ Sum.inl false :: t

def join (u v : Packet d) := pack u.length (u ++ v)

def control (active : Bool) (probe select : Address d) (p : Packet d) :=
  join [probe] (join [select] (join [Sum.inl active] p))

@[simp] theorem values_literal (u : Word) (x : Bits d) : values (literals u) x = u := by
  simp [values,literals,Function.comp_def,V19ProbeProofLoad.read]

@[simp] theorem values_field (f : Fin n → Fin d) (x : Bits d) :
    values (field f) x = List.ofFn (x ∘ f) := by
  simp [field,fetch,values,List.map_ofFn,Function.comp_def,V19ProbeProofLoad.read]

@[simp] theorem values_unit (b : Address d) (x : Bits d) :
    values [b] x = [V19ProbeProofLoad.read b x] := rfl

@[simp] theorem values_length (p : Packet d) (x : Bits d) : (values p x).length = p.length := by
  simp [values]

@[simp] theorem values_append (p q : Packet d) (x : Bits d) :
    values (p ++ q) x = values p x ++ values q x := by simp [values]

@[simp] theorem values_pack (m : ℕ) (p : Packet d) (x : Bits d) :
    values (pack m p) x = V19RoutineProofPair.pack m (values p x) := by
  rw [pack,values_append,values_literal]
  rfl

@[simp] theorem values_join (p q : Packet d) (x : Bits d) :
    values (join p q) x = V19RoutineProofSlice.joinWords (values p x) (values q x) := by
  rw [join,values_pack,values_append,V19RoutineProofSlice.joinWords,values_length]

@[simp] theorem values_control (active : Bool) (u v : Address d) (p : Packet d) (x : Bits d) :
    values (control active u v p) x = V19ProbeProofEnable.packet active
      (V19ProbeProofLoad.read u x,V19ProbeProofLoad.read v x) (values p x) := by
  rw [control,values_join,values_join,values_join,values_unit,values_unit,values_unit]
  rfl

def projection (c : Coin) (y h t : Packet d) (b : Address d) : Packet d :=
  pack c.total (pack c.flips (join y (join h (join t [b]))))

def gridMark (c : Coin) (k : ℕ) (h z : Packet d) (b : Address d) : Packet d :=
  pack c.total (pack c.flips (pack (2^k) (join h (join z [b]))))

def twist (y h : Packet d) (b : Address d) : Packet d :=
  join y (join h [b])

theorem projection_eq (c : Coin) (y h t : Packet d) (b : Address d)
    (x : Bits d) (v : Bits (w+1)) (g : Bits w) (a : c.Ticket)
    (Y : values y x = List.ofFn v) (H : values h x = List.ofFn g)
    (T : values t x = List.ofFn (ticket c a)) :
    values (projection c y h t b) x = projectPacket c v g a (V19ProbeProofLoad.read b x) := by
  simp only [projection,values_pack,values_join,values_unit,Y,H,T,ticket_serial,projectPacket]

theorem grid_eq (c : Coin) (k : ℕ) (h z : Packet d) (b : Address d)
    (x : Bits d) (g : Bits n) (a : Fin (2^k) × Bool)
    (H : values h x = List.ofFn g)
    (Z : values z x = List.ofFn ((V19FiniteGateSet.basis k).symm a.1))
    (B : V19ProbeProofLoad.read b x = a.2) :
    values (gridMark c k h z b) x = gridPacket c k g a := by
  have eq : List.ofFn ((V19FiniteGateSet.basis k).symm a.1) = V19ProbeProofFields.serial k a.1 := by
    have l := grid_serial k a
    change List.ofFn (Fin.append ((V19FiniteGateSet.basis k).symm a.1) (bit a.2)) = _ at l
    rw [List.ofFn_add] at l
    simpa [bit] using l
  simp only [gridMark,values_pack,values_join,values_unit,H,Z,B,eq,gridPacket]

theorem twist_eq (y h : Packet d) (b : Address d)
    (x : Bits d) (v : Bits (w+1)) (g : Bits w)
    (Y : values y x = List.ofFn v) (H : values h x = List.ofFn g) :
    values (twist y h b) x = twistPacket v g (V19ProbeProofLoad.read b x) := by
  simp only [twist,values_join,values_unit,Y,H,twistPacket]

end
end OwfCommit.V19EmitProofPacket
