import OwfCommit.Circuits.RowSynthesis.Frames
import OwfCommit.Circuits.RowSynthesis.Lenses
import OwfCommit.Circuits.RowSynthesis.Stable

/-! The full spaces of the two filters meet exactly on a clean
response input retaining the recorded target. Only the physical
encoding of an actual workspace occurs in these spaces. -/
namespace OwfCommit.RowSynthesisPlaces

open Matrix HeavyParentInstrument RowSynthesisField RowSynthesisFrames
open RowSynthesisWiring RowSynthesisLenses RowSynthesisLabels
open RowSynthesisCoin RowSynthesisProjection RowSynthesisPulse RowSynthesisPorts
open RowSynthesisRepeat (zero)
open RowOperatorSpec (Setup)
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

section
variable {w b n k : ℕ}

theorem unpack_eq {g g' : Bits (w+b)} {s s' : Bool} {u u' : Bits n} {y y' : Bits (w+1)}
    {h h' : Bits w} {v v' : Bits n} {z z' : Bits (k+1)}
    (eq : pack g s u y h v z = pack g' s' u' y' h' v' z') :
    g = g' ∧ s = s' ∧ u = u' ∧ y = y' ∧ h = h' ∧ v = v' ∧ z = z' := by
  obtain ⟨a,q⟩ := right_inj eq
  obtain ⟨f,hu⟩ := right_inj a
  obtain ⟨hg,hs⟩ := right_inj f
  obtain ⟨r,hz⟩ := right_inj q
  obtain ⟨b,hv⟩ := right_inj r
  obtain ⟨hy,hh⟩ := right_inj b
  exact ⟨hg,bit.injective hs,hu,hy,hh,hv,hz⟩

end

variable {w d p j : ℕ} {Q : Type} {P : Bits w → Program (Option (Bool × Q)) d}
variable (S : Setup P p j) (c : Coin) (n k pad : ℕ)
local notation "D" => CHVFullSpaceNode.dim P
local notation "L" => Label w c
local notation "TT" => total w c.bits n k
local notation "Y" => Bits (w+1)
local notation "QQ" => p+j+TT+2+pad
local notation "Z" => Fin (2^k) × Bool

def before (y : Y) : Bits TT :=
  pack (zero _) false (zero n) y (zero w) (zero n) (zero (k+1))

def ready (y : Y) (u : Bits n) (s : Bool) (l : L) : Bits TT :=
  pack (label w c l) s u y (zero w) (zero n) (zero (k+1))

def saved (y : Y) (z : Z) (v : Bits n) (h : Bits w) : Bits TT :=
  pack (zero _) false (zero n) y h v (grid k z)

def bare (y : Y) := panel S pad (before c n k y)

def offer (y : Y) (l : L) := panel S pad (ready c n k y (zero n) false l)

def live (y : Y) (_ : Unit) (u : Bits n) (a : (Fin D × L) × Bool) :=
  panel S pad (ready c n k y u a.2 a.1.2) a.1.1

def hold (y : Y) (z : Z) (v : Bits n) (a : Fin D × Bits w) :=
  panel S pad (saved c n k y z v a.2) a.1

def answer (y : Y) := RowSynthesisStable.all (live S c n k pad y)
def capture (y : Y) := RowSynthesisStable.all (hold S c n k pad y)

theorem bare_inj (y : Y) : Function.Injective (bare S c n k pad y) :=
  fun _ _ eq => (inject S pad eq).1

theorem answer_inj (y : Y) : Function.Injective (answer S c n k pad y) := by
  rintro ⟨⟨⟨⟨i,l⟩,s⟩,u⟩,⟨⟩⟩ ⟨⟨⟨⟨a,m⟩,e⟩,v⟩,⟨⟩⟩ eq
  obtain ⟨h,f⟩ := inject S pad eq
  obtain ⟨g,t,b,_⟩ := unpack_eq f
  exact Prod.ext (Prod.ext (Prod.ext (Prod.ext h ((label w c).injective g)) t) b) rfl

theorem capture_inj (y : Y) : Function.Injective (capture S c n k pad y) := by
  rintro ⟨⟨⟨i,h⟩,v⟩,z⟩ ⟨⟨⟨a,l⟩,u⟩,b⟩ eq
  obtain ⟨a,f⟩ := inject S pad eq
  obtain ⟨_,_,_,_,g,t,q⟩ := unpack_eq f
  exact Prod.ext (Prod.ext (Prod.ext a g) t) ((grid k).injective q)

def fresh : Set (Bits QQ) := ⋃ y : Y, Set.range (capture S c n k pad y)

theorem fresh_mem (y : Y) (i : Fin D) : bare S c n k pad y i ∈ fresh S c n k pad := by
  apply Set.mem_iUnion.mpr
  refine ⟨y,(((i,zero w),zero n),(grid k).symm (zero (k+1))),?_⟩
  simp only [capture,RowSynthesisStable.all,hold,saved,Equiv.apply_symm_apply]
  rfl

theorem done_mem (y : Y) (l : L) (i : Fin D) :
    offer S c n k pad y l i ∈ Set.range (answer S c n k pad y) :=
  ⟨((((i,l),false),zero n),()),rfl⟩

theorem apart {y z : Bits (w+1)} (ne : z ≠ y) (i : Fin D) :
    bare S c n k pad z i ∉ Set.range (capture S c n k pad y) := by
  rintro ⟨⟨⟨⟨a,h⟩,v⟩,b⟩,eq⟩
  exact ne (unpack_eq (inject S pad eq).2).2.2.2.1.symm

theorem cross (y : Y) :
    Set.range (answer S c n k pad y) ∩ fresh S c n k pad =
    Set.range (bare S c n k pad y) := by
  ext x
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨i,l⟩,s⟩,u⟩,⟨⟩⟩,rfl⟩,saved⟩
    obtain ⟨z,⟨⟨⟨a,h⟩,v⟩,b⟩,eq⟩ := Set.mem_iUnion.mp saved
    obtain ⟨g,t,b,_⟩ := unpack_eq (inject S pad eq).2
    refine ⟨i,?_⟩
    change panel S pad (before c n k y) i = panel S pad (ready c n k y u s l) i
    unfold before ready
    dsimp only at g t b
    rw [← g,← t,← b]
  · rintro ⟨i,rfl⟩
    refine ⟨⟨((((i,(label w c).symm (zero _)),false),zero n),()),?_⟩,fresh_mem S c n k pad y i⟩
    simp only [answer,RowSynthesisStable.all,live,ready,Equiv.apply_symm_apply]
    rfl

end
end OwfCommit.RowSynthesisPlaces
