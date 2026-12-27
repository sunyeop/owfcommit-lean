import OwfCommit.Circuits.RowSynthesis.Reform
import OwfCommit.Circuits.RowSynthesis.Places

/-! Single-pass readout on the measured environment. The readout
compares the non-output fields to the clean pattern and reads a live
control only when the coin denotes the unflipped branch. -/
namespace OwfCommit.RowSynthesisPost

open Matrix HeavyParentInstrument
open RowSynthesisCoin RowSynthesisLenses RowSynthesisFrames RowSynthesisReform
open RowSynthesisLabels RowSynthesisPlaces RowSynthesisProjection RowSynthesisObserved
open RowSynthesisRepeat (zero)
open CHVFullSpaceNode (Workspace binary liveControl)
open RowOperatorSpec (Setup)
open private OwfCommit.CHVFullSpaceNode.getLive from OwfCommit.Extraction.CHV.FullSpaceNode
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

section
variable {w d p j : ℕ} {Q : Type} {P : Bits w → Program (Option (Bool × Q)) d}
  (S : Setup P p j) (c : Coin) (n k pad : ℕ)
local notation "L" => Label w c
local notation "Y" => Bits (w+1)
local notation "T" => total w c.bits n k
local notation "E" => env j T pad

def save (y : Y) (l : L) (s : Workspace P) : Bits E :=
  mark S pad (ready c n k y (zero n) false l) s

theorem save_eq {y z : Y} {l m : L} {s h : Workspace P}
    (eq : save S c n k pad y l s = save S c n k pad z m h) :
    y = z ∧ l = m ∧ s = h := by
  obtain ⟨a,b⟩ := mark_eq S pad eq
  obtain ⟨g,_,_,e,_⟩ := unpack_eq a
  exact ⟨e,(label w c).injective g,b⟩

def normalTag : Tag P c ↪ Bits E where
  toFun x := save S c n k pad (zero _) x.1 x.2
  inj' _ _ h := Prod.ext (save_eq S c n k pad h).2.1 (save_eq S c n k pad h).2.2

def switchTag : Y × Tag P c ↪ Bits E where
  toFun x := save S c n k pad x.1 x.2.1 x.2.2
  inj' _ _ h := by
    obtain ⟨a,b,c⟩ := save_eq S c n k pad h
    exact Prod.ext a (Prod.ext b c)

def decoder (h : Bits w) (a : Bits j) : Option Q := liveControl P h (Function.invFun S.code a)

theorem decoder_ok (h : Bits w) (s : Workspace P) :
    decoder S h (S.code s) = liveControl P h s := by
  rw [decoder,Function.leftInverse_invFun S.code.injective s]

end

section
variable (j t pad : ℕ)

def workspace (x : Bits (env j t pad)) : Bits j :=
  fun i => x (Fin.castAdd pad (Fin.castAdd 2 (Fin.castAdd t i)))

def fields (x : Bits (env j t pad)) : Bits t :=
  fun i => x (Fin.castAdd pad (Fin.castAdd 2 (Fin.natAdd j i)))

end

variable {w d p j : ℕ} {Q : Type} {P : Bits w → Program (Option (Bool × Q)) d}
  (S : Setup P p j) (c : Coin) (n k pad : ℕ)
local notation "L" => Label w c
local notation "Y" => Bits (w+1)
local notation "T" => total w c.bits n k
local notation "E" => env j T pad

def selected (w : ℕ) (c : Coin) (n k : ℕ) (u : Bits (total w c.bits n k)) :=
  (label w c).symm (u ∘ active w c.bits n k)

def found (w : ℕ) (c : Coin) (n k : ℕ) (u : Bits (total w c.bits n k)) := u ∘ target w c.bits n k

def read (decode : Bits w → Bits j → Option Q) (g : Bits j) (l : L) :=
  if l.2.1 = some false then (decode l.1 g).map (fun q => (l.1,g S.reply,q)) else none

def regular (decode : Bits w → Bits j → Option Q) (x : Bits E) :=
  let u := fields j T pad x
  let l := selected w c n k u
  if u = ready c n k (zero _) (zero n) false l then
    read S c decode (workspace j T pad x) l else none

def switching (decode : Bits w → Bits j → Option Q) (x : Bits E) :=
  let u := fields j T pad x
  let l := selected w c n k u
  let y := found w c n k u
  if u = ready c n k y (zero n) false l then
    (read S c decode (workspace j T pad x) l).map (fun (h,b,q) => (h,b,q,y)) else none

theorem workspace_eq {t : ℕ} (u : Bits t) (s : Workspace P) :
    workspace j t pad (mark S pad u s) = S.code s := by
  funext i
  simp [workspace,mark]

theorem fields_eq {t : ℕ} (u : Bits t) (s : Workspace P) :
    fields j t pad (mark S pad u s) = u := by
  funext i
  simp [fields,mark]

theorem selected_ready (y : Y) (l : L) :
    selected w c n k (ready c n k y (zero n) false l) = l := by
  rw [selected,ready,active_at,Equiv.symm_apply_apply]

theorem found_ready (y : Y) (l : L) :
    found w c n k (ready c n k y (zero n) false l) = y := target_at ..

variable (decode : Bits w → Bits j → Option Q) (law : ∀ h s, decode h (S.code s) = liveControl P h s)

include law in
theorem read_eq (l : L) (s : Workspace P) :
    read S c decode (S.code s) l = RowSynthesisRead.reply P c (l,s) := by
  rcases l with ⟨h,⟨_ | (_ | _),v⟩⟩ <;>
    simp [read,law,S.bit,RowSynthesisRead.reply,out,OwfCommit.CHVFullSpaceNode.getLive]
  cases liveControl P h s <;> rfl

include law in
theorem regular_eq (a : Tag P c) :
    regular S c n k pad decode (normalTag S c n k pad a) = RowSynthesisRead.reply P c a := by
  change regular S c n k pad decode (save S c n k pad (zero _) a.1 a.2) = _
  simp only [regular,save,fields_eq,selected_ready,ite_true,workspace_eq,read_eq S c decode law]

include law in
theorem switching_eq (a : Y × Tag P c) :
    switching S c n k pad decode (switchTag S c n k pad a) = RowSynthesisRead.report P c a := by
  change switching S c n k pad decode (save S c n k pad a.1 a.2.1 a.2.2) = _
  simp only [switching,save,fields_eq,selected_ready,found_ready,ite_true,workspace_eq,
    read_eq S c decode law,RowSynthesisRead.report]

theorem regular_support (u : Bits T) (s : Workspace P)
    (on : regular S c n k pad decode (mark S pad u s) ≠ none) :
    mark S pad u s ∈ Set.range (normalTag S c n k pad) := by
  simp only [regular,fields_eq] at on
  split at on
  · rename_i eq
    exact ⟨(selected w c n k u,s),congrArg (fun x => mark S pad x s) eq.symm⟩
  · contradiction

theorem switching_support (u : Bits T) (s : Workspace P)
    (on : switching S c n k pad decode (mark S pad u s) ≠ none) :
    mark S pad u s ∈ Set.range (switchTag S c n k pad) := by
  simp only [switching,fields_eq] at on
  split at on
  · rename_i eq
    exact ⟨(found w c n k u,selected w c n k u,s),congrArg (fun x => mark S pad x s) eq.symm⟩
  · contradiction

end
end OwfCommit.RowSynthesisPost
