import OwfCommit.Extraction.CHV.PivotColumnsAddress
import OwfCommit.Extraction.CHV.FullSpaceNode

/-! A polynomial-width encoding of the entire two-send workspace.
The spare pair records the xor between the reported path and the
path in the Kraus rank. It is identically zero on chronological
columns, including prompt aborts. -/
namespace OwfCommit.PivotCircuitAddress

open ClassicalInteraction NativeSenderOpening ProverInstruments
open CHVWireOracle CHVPivotColumnsNative CHVPivotColumns
open CHVFullSpaceNode (Workspace binary)
open scoped Classical
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 900000

variable (C : Circuit) (live : Transcript → Bool) (j : ℕ) (q : Coordinate C) (row : Message)
  {cap : ℕ} (encode : ∀ s t x, Fin (C.send s t x).outcomes ↪ Bits cap)
  (single : ∀ s t x a, (C.send s t x).instrument.rank a ≤ 1)

private theorem split {n m : ℕ} {a b : Bits n} {x y : Bits m}
    (h : Fin.append a x = Fin.append b y) : a = b ∧ x = y := by
  constructor
  · funext i
    simpa using congrFun h (Fin.castAdd m i)
  · funext i
    simpa using congrFun h (Fin.natAdd n i)

def lastBits : (r : Option (Message × Coordinate C)) → (next C live j r).Path → Bits cap
  | none, _ => fun _ => false
  | some (_,mid), b => encode (j+1) mid.1 mid.2 b

theorem lastBits_injective (r : Option (Message × Coordinate C)) :
    Function.Injective (lastBits C live j encode r) := by
  rcases r with _ | ⟨_,mid⟩
  · exact fun a b _ => Subsingleton.elim (α := Unit) a b
  · exact (encode (j+1) mid.1 mid.2).injective

abbrev Reports := (Pivot C live j q row).Path

def pathBits (a : Reports C live j q row) : Bits (cap+cap) :=
  Fin.append (encode j q.1 q.2 a.1)
    (lastBits C live j encode ((prompt C live j q row).report a.1) a.2)

theorem pathBits_injective : Function.Injective (pathBits C live j q row encode) := by
  rintro ⟨a,b⟩ ⟨a',b'⟩ eq
  have h := split eq
  have ha := (encode j q.1 q.2).injective h.1
  change a = a' at ha
  subst a'
  have hb : b = b' := lastBits_injective C live j encode _ h.2
  subst b'
  rfl

local notation "I₀" => (prompt C live j q row).instrument
local notation "J₀" => fun a => (ack C live j q row a).instrument

def actualPath (z : Reports C live j q row)
    (k : Fin ((Pivot C live j q row).instrument.rank z)) : Reports C live j q row :=
  let p := actualIndex I₀ (J₀) z k
  ⟨p.1,p.2.2.1⟩

include single in
private theorem actual_injective :
    Function.Injective (fun x : ActualFine I₀ (J₀) =>
      (⟨x.1,x.2.2.1⟩ : Reports C live j q row)) := by
  have last (r : Option (Message × Coordinate C)) (b : (next C live j r).Path) :
      (next C live j r).instrument.rank b ≤ 1 := by
    rcases r with _ | ⟨_,mid⟩
    · exact Nat.le_refl _
    · exact single (j+1) mid.1 mid.2 b
  rintro ⟨a,i,b,k⟩ ⟨a',i',b',k'⟩ eq
  change (⟨a,b⟩ : Reports C live j q row) = ⟨a',b'⟩ at eq
  cases eq
  have eqi : i = i' := by
    apply Fin.ext
    have h : (I₀).rank a ≤ 1 := single j q.1 q.2 a
    omega
  have eqk : k = k' := by
    apply Fin.ext
    have h : ((J₀) a).rank b ≤ 1 := last _ b
    omega
  subst i'
  subst k'
  rfl

include single in
theorem actualPath_injective (z : Reports C live j q row) :
    Function.Injective (actualPath C live j q row z) :=
  fun _ _ h => (actualIndex I₀ (J₀) z).injective
    (actual_injective C live j q row single h)

theorem actualPath_encode (z : Reports C live j q row) (p : Fine I₀ (J₀) z) :
    actualPath C live j q row z (encodeFine I₀ (J₀) z p) = z := by
  unfold actualPath encodeFine
  rw [Equiv.apply_symm_apply]
  rfl

def difference {n : ℕ} (x y : Bits n) : Bits n := fun i => xor (x i) (y i)

theorem difference_injective {n : ℕ} (x : Bits n) : Function.Injective (difference x) := by
  intro y z h
  funext i
  have a := congrFun h i
  change xor (x i) (y i) = xor (x i) (z i) at a
  cases hx : x i <;> simp [hx] at a <;> exact a

@[simp] theorem difference_self {n : ℕ} (x : Bits n) : difference x x = fun _ => false := by
  funext i
  simp [difference]

def spare (z : Reports C live j q row) (k : Fin ((Pivot C live j q row).instrument.rank z)) :=
  difference (pathBits C live j q row encode z)
    (pathBits C live j q row encode (actualPath C live j q row z k))

include single in
theorem spare_injective (z : Reports C live j q row) :
    Function.Injective (spare C live j q row encode z) :=
  fun _ _ h => actualPath_injective C live j q row single z
    (pathBits_injective C live j q row encode (difference_injective _ h))

theorem spare_zero (z : Reports C live j q row) (p : Fine I₀ (J₀) z) :
    spare C live j q row encode z (encodeFine I₀ (J₀) z p) = fun _ => false := by
  rw [spare,actualPath_encode,difference_self]

/-- The first two fields store the two actual environment words. The
suffix stores a spare register, the row, a spare path and two flags. -/
def width (cap w extra : ℕ) := (cap + cap) + (extra + (w + ((cap+cap) + 2)))

def pack {w : ℕ} (extra : ℕ) (out : Bits (cap+cap)) (h : Bits w)
    (padding : Bits (cap+cap)) (reply tag : Bool) : Bits (width cap w extra) :=
  Fin.append out (Fin.append (fun _ : Fin extra => false)
    (Fin.append h (Fin.append padding (fun i : Fin 2 => if i = 0 then reply else tag))))

theorem pack_injective {w extra : ℕ} {a b x y : Bits (cap+cap)} {h g : Bits w} {u v r s : Bool}
    (eq : pack extra a h x u r = pack extra b g y v s) :
    a = b ∧ h = g ∧ x = y := by
  have e := split eq
  have p := split (split e.2).2
  exact ⟨e.1,p.1,(split p.2).1⟩

def flag (cap w extra : ℕ) (i : Fin 2) : Fin (width cap w extra) :=
  Fin.natAdd (cap+cap) (Fin.natAdd extra (Fin.natAdd w (Fin.natAdd (cap+cap) i)))

theorem pack_flag {w : ℕ} (extra : ℕ) (out : Bits (cap+cap)) (h : Bits w)
    (padding : Bits (cap+cap)) (reply tag : Bool) (i : Fin 2) :
    pack extra out h padding reply tag (flag cap w extra i) = if i = 0 then reply else tag := by
  simp [pack,flag]

end
end OwfCommit.PivotCircuitAddress
