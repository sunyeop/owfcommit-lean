import OwfCommit.Circuits.Ancillas.Coin
import OwfCommit.Circuits.Ancillas.Family
import OwfCommit.Circuits.Ancillas.Generator
import OwfCommit.Circuits.Ancillas.Continuation

/-!
# A uniform implementation of the one-bit experiment

The generator prints a constant Hadamard instruction. The deterministic
observer reads the last bit of its input, with no delimiter or external
input length, and writes a framed report. A single compiled network
realizes this experiment throughout any polynomially bounded input domain.
-/
namespace OwfCommit.FreshAncilla.Coin

open CircuitDefer (Queries Program Valid)
open CircuitModel (Network Interface)
open CircuitContinuation (Equivalent Report)
open CircuitFeedforward (encode poly_iff)
open SharedOpening (decodeReport reportFrame)
open SharedOpeningProgram (Hardware)
open WordAlgorithmCalc (Fits Computes identity)
open WordAlgorithmJoin (digits number)
open WordAlgorithmRelease (literal)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000
set_option maxRecDepth 2600

def framed (b : Bool) : Message := true :: reportFrame [b] []
def observer (h : Bits (1+0)) : Message := framed (h 0)

theorem decode : decodeReport ∘ observer = observe := by
  funext h
  exact SharedOpening.decodeReport_frame _ _

variable {X : Type} {r : X → ℕ} {u : X → Message}

theorem generated (F : Fits r u) :
    Generated r u (q := fun _ => 0) (w := fun _ => 1) (s := fun _ => 0)
      (fun _ => toss) (fun _ => observer) := by
  constructor
  · exact (poly_iff F).mpr (literal F (encode toss))
  · let I := Queries (fun _ : X => 1+0)
    let n := fun i : I => r i.1
    let z := fun i : I => u i.1 ++ List.ofFn i.2
    have fit : Fits n z := by
      apply ((F.add (WordAlgorithmGrowth.const r 1)).restrict (fun i : I => i.1)).mono
      intro i
      simp [z]
    apply (poly_iff fit).mpr
    have src := identity n z
    have L := HonestImplementationBits.len fit src
    have len : Computes n z (digits (fun i : I => (u i.1).length)) := by
      apply WordAlgorithmSum.numEq (WordAlgorithmSub.minus fit L (number fit 1))
      intro i
      simp [z]
    have last : Computes n z (fun i : I => [i.2 0]) := by
      apply (WordAlgorithmSlice.drop fit src len).output
      intro i
      unfold z
      rw [List.drop_left,List.ofFn_succ,List.ofFn_zero]
    apply (WordAlgorithmBit.byBit fit last (literal fit (framed true))
      (literal fit (framed false))).output
    intro i
    change (if i.2 0 then framed true else framed false) = framed (i.2 0)
    cases i.2 0 <;> rfl

theorem implemented {I : Interface}
    (M : Implements r u (q := fun _ => 0) (w := fun _ => 1) (s := fun _ => 0)
      (fun _ => toss) (fun _ => observer) I) (x : X) :
    Equivalent coin (I.act (r x) 1 (u x)) := by
  unfold coin
  rw [← decode]
  exact deferred (q := 0) (w := 1) toss valid I (r x) (u x) observer
    (M.load x) (M.read x)

theorem uniform_network (F : Fits r u) :
    ∃ P : Hardware,
      Compiled r u (q := fun _ => 0) (w := fun _ => 1) (s := fun _ => 0)
        (fun _ => toss) (fun _ => observer) P ∧
      ∀ x, Equivalent coin ((Network.ofHardware P).denote.act (r x) 1 (u x)) := by
  obtain ⟨U,O⟩ := (generated_iff F).mp (generated F)
  obtain ⟨P,hP⟩ := compile_uniform U F O
  exact ⟨P,hP,implemented hP.network⟩

theorem uniform_separation (F : Fits r u) :
    ∃ N : Network, WordAlgorithmGrowth.Poly id N.budget ∧
      ∀ (x : X) (s : ℕ) (A : Program 0 s) (ok : Valid A) (t : Bits s → Report),
        ¬ Equivalent (N.denote.act (r x) 1 (u x)) (CircuitDefer.action A ok t) := by
  obtain ⟨P,hP,E⟩ := uniform_network F
  exact ⟨Network.ofHardware P,hP.polynomial,fun x _ A ok t h =>
    separation A ok t (Equivalent.trans (E x) h)⟩

/-- One polynomial network, independent of both the public size and
the actual word, works for all requests of length at most that size. -/
theorem all_inputs :
    ∃ N : Network, WordAlgorithmGrowth.Poly id N.budget ∧
      ∀ (n : ℕ) (z : Message), z.length ≤ n →
        Equivalent coin (N.denote.act n 1 z) ∧
        ∀ (s : ℕ) (A : Program 0 s) (ok : Valid A) (t : Bits s → Report),
          ¬ Equivalent (N.denote.act n 1 z) (CircuitDefer.action A ok t) := by
  let D := {p : ℕ × Message // p.2.length ≤ p.1}
  let size := fun x : D => x.val.1
  let input := fun x : D => x.val.2
  have F : Fits size input := (WordAlgorithmGrowth.self size).mono (fun x => x.property)
  obtain ⟨P,hP,E⟩ := uniform_network F
  refine ⟨Network.ofHardware P,hP.polynomial,?_⟩
  intro n z le
  have e : Equivalent coin ((Network.ofHardware P).denote.act n 1 z) := E ⟨(n,z),le⟩
  exact ⟨e,fun _ A ok t h => separation A ok t (e.trans h)⟩

end
end OwfCommit.FreshAncilla.Coin
