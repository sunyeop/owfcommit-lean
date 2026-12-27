import OwfCommit.Circuits.Printing.Box
import OwfCommit.Circuits.Printing.Format
import OwfCommit.Circuits.Ancillas.Snapshot
import OwfCommit.Circuits.Ancillas.Uniform

/-!
# Classical responses of a finite program on the padded request

The bit sender appends the encoded numerical address, whereas the
graph prover appends the work bits in order. The original gate parser
decides whether the observer is enabled, even for a rejected request.
Both computations use only the padded word and the measured bits.
-/
namespace OwfCommit.PrintedCircuit.Static.Window.Mode

open AdaptiveSender (Input input fits)
open UniformTuringMachine (Polynomial)
open CircuitStandard (Width width_iff)
open CircuitInverter (sized_iff)
open FreshAncilla (Simple Generated generated_iff)
open CircuitDefer (Queries)
open CircuitModel (machine Interface)
open CircuitFeedforward (poly_iff)
open WordAlgorithmCalc (Fits Computes identity)
open WordAlgorithmJoin (digits)
open WordAlgorithmRelease (literal)
open WordAlgorithmBit (byBit)
open GateArithmeticPacket (cat)
open SharedOpeningProgram (Hardware guarded adaptive)
open FiniteGateSet (basis)
open NPRowCodec (encodeNat)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3100

variable (f : Mode)

def raw {m : ℕ} (h : Bits m) : Message :=
  match f with
  | .bit => encodeNat (basis m h).val
  | .graph => List.ofFn h

def response (M : Hardware) (q : ℕ → ℕ) {c k : ℕ} (x : Input c k)
    (h : Bits (Simple.snapshot M x.n (q x.n) x.w).work) : Message :=
  (machine M).result x.n ((machine M).select x.n (2^q x.n) x.w).2 (x.w ++ f.raw h)

section Routines
variable {X : Type} {r m n p : X → ℕ} {u v : X → Message}

theorem raw_computes {h : ∀ x, Bits (m x)} (F : Fits r u)
    (H : Computes r u (fun x => List.ofFn (h x))) :
    Computes r u (fun x => f.raw (h x)) := by
  cases f with
  | bit => exact Tag.encode (h := h) F H
  | graph => exact H

theorem read_computes (M : Hardware) (F : Fits r u) (N : Computes r u (digits n))
    (V : Computes r u v) :
    Computes r u (fun x => (machine M).read (n x) (v x)) := by
  apply (WordAlgorithmTotal.machine F (guarded M.observer)
    (cat F (literal F [true]) V) N).2.1.output
  intro x
  exact (CircuitModel.observed (guarded M.observer) (n x) (true :: v x)).symm

theorem enabled_computes (M : Hardware) (F : Fits r u) (N : Computes r u (digits n))
    (P : Computes r u (digits p)) (V : Computes r u v) :
    Computes r u (fun x => [((machine M).select (n x) (2^p x) (v x)).2]) := by
  have d : ∀ x, 2^Nat.clog 2 (2^p x) = 2^p x := by
    intro x
    rw [Nat.clog_pow _ _ Nat.one_lt_two]
  have a := VerifierInputLoad.describe M F V N (d := fun x => 2^p x) d
    (by simpa only [Nat.clog_pow _ _ Nat.one_lt_two] using P)
  apply a.ready.output
  intro x
  simp only [machine,Interface.select]
  cases adaptive M (n x) (2^p x) (v x) <;> rfl

end Routines

theorem early (M : Hardware) (c k : ℕ) :
    Polynomial (Input.n (c := c) (k := k)) input (fun x => (machine M).read x.n x.w) := by
  have F := fits c k
  exact (poly_iff F).mpr (read_computes M F
    (WordAlgorithmPair.head (a := Input.n) (v := Input.w) F)
    (WordAlgorithmPair.tail (a := Input.n) (v := Input.w) F))

theorem generated (M : Hardware) {q : ℕ → ℕ} (Q : Width q) (c k : ℕ) :
    Generated (Input.n (c := c) (k := k)) word
      (fun x => (Simple.snapshot M x.n (q x.n) x.w).body) (fun x => f.response M q x) := by
  let S := fun x : Input c k => Simple.snapshot M x.n (q x.n) x.w
  have F := word_fits c k
  have N := word_n c k
  have V := word_w c k
  have P : Computes (Input.n (c := c) (k := k)) word (digits fun x => q x.n) :=
    N.seq (((sized_iff q).mp ((width_iff q).mp Q)).restrict Input.n)
  have W := Simple.snapshot_space M F N P V
  have U := Simple.uniform (C := S) F P W (Simple.snapshot_steps M F N P V)
  refine (generated_iff F).mpr ⟨U,?_⟩
  let m := fun x : Input c k => (S x).work
  let j := fun i : Queries m => i.1
  have bound := WordAlgorithmJoin.size F W
  have G := appended_fit F bound
  have A := (frame_ok c k).read m bound
  have T : Computes (fun i : Queries m => i.1.n) (appended word m)
      (fun i => List.ofFn i.2) := by
    apply (WordAlgorithmSlice.drop G (identity _ _) (HonestImplementationBits.len G A)).output
    intro i
    exact List.drop_left
  have D := A.seq ((enabled_computes M F N P V).restrict j)
  have R := read_computes M G (A.seq (N.restrict j))
    (cat G (A.seq (V.restrict j)) (f.raw_computes (h := fun i => i.2) G T))
  exact byBit G D R (literal G [])

end
end OwfCommit.PrintedCircuit.Static.Window.Mode
