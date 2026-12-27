import OwfCommit.Circuits.Printing.Hardware
import OwfCommit.Circuits.Ancillas.SourceInstall

/-!
# Self-delimiting requests and appended measurements

The classical observer receives one unpunctuated string. The printed
circuit gets only the request. These conditions identify where it
ends even if extra wires, of any polynomially bounded length, follow.
The standard framing sends the public size and the request length
in unary. The statement source already has a self-delimiting request.
-/
namespace OwfCommit.PrintedCircuit.Static

open CircuitDefer (Queries)
open WordAlgorithmGrowth (Poly self)
open WordAlgorithmCalc (Computes Fits identity)
open WordAlgorithmJoin (digits plus number)
open WordAlgorithmPair (pair pack bounded head tail pack_len)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmSlice (take drop)
open CircuitAdaptiveSource (request)
open SharedOpeningProgram (Query)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

variable {X : Type} {r a : X → ℕ} {u : X → Message}

def appended (u : X → Message) (a : X → ℕ) (i : Queries a) :=
  u i.1 ++ List.ofFn i.2

theorem appended_fit (I : Fits r u) (T : Poly r a) :
    Fits (fun i : Queries a => r i.1) (appended u a) := by
  apply ((I.add T).restrict (fun i : Queries a => i.1)).mono
  intro i
  simp only [appended,List.length_append,List.length_ofFn,le_refl]

structure Framed (r : X → ℕ) (u : X → Message) : Prop where
  fits : Fits r u
  bound : Poly (fun x => (u x).length) r
  read : ∀ a : X → ℕ, Poly r a → Computes (fun i : Queries a => r i.1)
    (appended u a) (fun i => u i.1)

def frame (r : X → ℕ) (u : X → Message) :=
  pair r (pair (fun x => (u x).length) u)

theorem from_length {r : X → ℕ} {u v : X → Message} (I : Fits r u)
    (L : Computes r u (digits fun x => (v x).length))
    (t : X → Message) (h : ∀ x, u x = v x ++ t x) : Computes r u v := by
  apply (take I (identity _ _) L).output
  intro x
  conv => lhs; arg 2; rw [h x]
  exact List.take_left ..

theorem framed (I : Fits r u) : Framed r (frame r u) := by
  have L : Fits r (frame r u) := bounded (self _) (bounded I I)
  refine ⟨L,(self _).mono (fun x => by simp only [frame,pair,pack_len]; omega),?_⟩
  intro a T
  let R (i : Queries a) := r i.1
  let U (i : Queries a) := (u i.1).length
  let V := appended (frame r u) a
  have B := appended_fit L T
  have c : Computes R V (pair R (pair U (appended u a))) := by
    apply (identity R V).output
    intro i
    simp only [V,appended,frame,pair,pack,List.append_assoc,List.cons_append,U,R]
  have t := c.seq (tail (fits_of_computes c B))
  have p := c.seq (head (fits_of_computes c B))
  have l := t.seq (head (fits_of_computes t B))
  have y := plus B p (plus B (plus B l (plus B l (number B 1))) (number B 1))
  apply from_length B _ (fun i => List.ofFn i.2) (fun _ => rfl)
  exact y.output fun i => by simp only [digits,frame,pair,pack_len,U,R]

theorem source_framed : Framed id request := by
  have L := CircuitAdaptiveSource.fits
  refine ⟨L,(self _).mono (fun n => by simp [request,Query.encode,GateStream.unary]; omega),?_⟩
  intro a T
  let R (i : Queries a) := i.1
  have B := appended_fit L T
  have d : Computes R (appended request a) (pair R (fun i => List.ofFn i.2)) := by
    apply (drop B (identity _ _) (number B 2)).output
    intro i
    change (pack i.1 [] ++ List.ofFn i.2) = _
    simp [pair,pack,R]
  have p := d.seq (head (fits_of_computes d B))
  apply from_length B _ (fun i => List.ofFn i.2) (fun _ => rfl)
  exact (plus B p (number B 3)).output fun i => by
    simp [digits,request,Query.encode,GateStream.unary,R]

end OwfCommit.PrintedCircuit.Static
