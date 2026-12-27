import OwfCommit.Circuits.RowSynthesis.Field
import OwfCommit.Circuits.RowSynthesis.Labels

/-! Disjoint row fields avoid any reuse of rejected probes. A
switch uses the first field of the saved output for its Fourier label
and retains that label throughout the final row preparation. -/
namespace OwfCommit.RowSynthesisFrames

open RowSynthesisCoin RowSynthesisLabels RowSynthesisField RowSynthesisWiring
open RowSynthesisWalsh (Field)
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

def resp (w b n : ℕ) := w+b+1+n
def recd (w n k : ℕ) := w+1+w+n+(k+1)
def total (w b n k : ℕ) := resp w b n + recd w n k

variable {w b n k : ℕ}

def response (g : Bits (w+b)) (s : Bool) (u : Bits n) : Bits (resp w b n) :=
  Fin.append (Fin.append g (bit s)) u

def record (y : Bits (w+1)) (h : Bits w) (v : Bits n) (z : Bits (k+1)) :
    Bits (recd w n k) :=
  Fin.append (Fin.append (Fin.append y h) v) z

def pack (g : Bits (w+b)) (s : Bool) (u : Bits n)
    (y : Bits (w+1)) (h : Bits w) (v : Bits n) (z : Bits (k+1)) :
    Bits (total w b n k) :=
  Fin.append (response g s u) (record y h v z)

def active (w b n k : ℕ) : Fin (w+b) ↪ Fin (total w b n k) :=
  ((more _ 1).trans (more _ n)).trans (more _ (recd w n k))

def row (w b n k : ℕ) : Fin w ↪ Fin (total w b n k) :=
  (more w b).trans (active w b n k)

def serial (w b n k : ℕ) : Fin b ↪ Fin (total w b n k) :=
  (after w b).trans (active w b n k)

def selector (w b n k : ℕ) : Fin 1 ↪ Fin (total w b n k) :=
  ((after (w+b) 1).trans (more _ n)).trans (more _ (recd w n k))

def votes (w b n k : ℕ) : Fin n ↪ Fin (total w b n k) :=
  (after (w+b+1) n).trans (more _ (recd w n k))

def target (w b n k : ℕ) : Fin (w+1) ↪ Fin (total w b n k) :=
  (((more (w+1) w).trans (more _ n)).trans (more _ (k+1))).trans (after (resp w b n) _)

def fourier (w b n k : ℕ) : Fin w ↪ Fin (total w b n k) :=
  (⟨Fin.succ,fun _ _ h => Fin.succ_injective _ h⟩ : Fin w ↪ Fin (w+1)).trans (target w b n k)

def probe (w b n k : ℕ) : Fin w ↪ Fin (total w b n k) :=
  (((after (w+1) w).trans (more _ n)).trans (more _ (k+1))).trans (after (resp w b n) _)

def history (w b n k : ℕ) : Fin n ↪ Fin (total w b n k) :=
  ((after (w+1+w) n).trans (more _ (k+1))).trans (after (resp w b n) _)

def finalGrid (w b n k : ℕ) : Fin (k+1) ↪ Fin (total w b n k) :=
  (after (w+1+w+n) (k+1)).trans (after (resp w b n) _)

variable (g : Bits (w+b)) (s : Bool) (u : Bits n)
    (y : Bits (w+1)) (h : Bits w) (v : Bits n) (z : Bits (k+1))

theorem active_field (b : ℕ) :
    Field (active w b n k) (fun x => pack x s u y h v z) :=
  left (left (left base (bit s)) u) (record y h v z)

theorem selector_field :
    Field (selector w b n k) (fun x => pack g (bit.symm x) u y h v z) := by
  have law := left (left (right (base (n := 1)) g) u) (record y h v z)
  simp only [pack,response,Equiv.apply_symm_apply]
  exact law

theorem votes_field :
    Field (votes w b n k) (fun x => pack g s x y h v z) :=
  left (right base (Fin.append g (bit s))) (record y h v z)

theorem target_field :
    Field (target w b n k) (fun x => pack g s u x h v z) :=
  right (left (left (left base h) v) z) (response g s u)

theorem probe_field :
    Field (probe w b n k) (fun x => pack g s u y x v z) :=
  right (left (left (right base y) v) z) (response g s u)

theorem history_field :
    Field (history w b n k) (fun x => pack g s u y h x z) :=
  right (left (right base (Fin.append y h)) z) (response g s u)

theorem grid_field (k : ℕ) :
    Field (finalGrid w b n k) (fun x => pack g s u y h v x) :=
  right (right base (Fin.append (Fin.append y h) v)) (response g s u)

theorem active_at : pack g s u y h v z ∘ active w b n k = g :=
  funext ((active_field s u y h v z b).read g)

theorem row_at : pack g s u y h v z ∘ row w b n k = fun i => g (Fin.castAdd b i) :=
  congrArg (fun f => f ∘ (more w b)) (active_at g s u y h v z)

theorem serial_at : pack g s u y h v z ∘ serial w b n k = fun i => g (Fin.natAdd w i) :=
  congrArg (fun f => f ∘ (after w b)) (active_at g s u y h v z)

theorem selector_at : pack g s u y h v z (selector w b n k 0) = s := by
  have law := (selector_field g u y h v z).read (bit s) 0
  rw [Equiv.symm_apply_apply] at law
  exact law

theorem votes_at : pack g s u y h v z ∘ votes w b n k = u :=
  funext ((votes_field g s y h v z).read u)

theorem target_at : pack g s u y h v z ∘ target w b n k = y :=
  funext ((target_field g s u h v z).read y)

theorem fourier_at : pack g s u y h v z ∘ fourier w b n k = Fin.tail y :=
  funext fun i => congrFun (target_at g s u y h v z) i.succ

theorem probe_at : pack g s u y h v z ∘ probe w b n k = h :=
  funext ((probe_field g s u y v z).read h)

theorem history_at : pack g s u y h v z ∘ history w b n k = v :=
  funext ((history_field g s u y h z).read v)

theorem grid_at : pack g s u y h v z ∘ finalGrid w b n k = z :=
  funext ((grid_field g s u y h v k).read z)

end
end OwfCommit.RowSynthesisFrames
