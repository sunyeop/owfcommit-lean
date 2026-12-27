import OwfCommit.Recording.PhaseProbes.Fields
import OwfCommit.Machines.WordAlgorithms.History

/-! Self-delimiting terminal inputs for a single uniform family.
Each bit string and the transcript can have arbitrary length. -/
namespace OwfCommit.TerminalTableInput
open StackProgramCode WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin WordAlgorithmPair
open WordAlgorithmSlice (joinWords joinedLen)
open WordAlgorithmTrace (record)
open WordAlgorithmHistory (History)
open PhaseProbeFields (fields words)
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

def packet (n i : ℕ) (tape target entry : Word) (t : Transcript) (c : Word) (pol : Bool) :=
  pack n (pack i (joinWords tape (joinWords target (joinWords entry
    (joinWords (record t) (joinWords c [pol]))))))

theorem length (n i : ℕ) (tape target entry : Word) (t : Transcript) (c : Word) (pol : Bool) :
    (packet n i tape target entry t c pol).length ≤
      3*(n+i+tape.length+target.length+entry.length+(record t).length+c.length+32) := by
  simp only [packet,pack_len,joinedLen,List.length_cons,List.length_nil]
  omega

variable {X : Type}

theorem extract (n i : X → ℕ) (tape target entry : X → Word) (t : X → Transcript)
    (c : X → Word) (pol : X → Bool) :
    let u := fun x => packet (n x) (i x) (tape x) (target x) (entry x) (t x) (c x) (pol x)
    let r := fun x => (u x).length
    Fits r u ∧ Computes r u (digits r) ∧ Computes r u (digits n) ∧
    Computes r u (digits i) ∧ Computes r u tape ∧ Computes r u target ∧
    Computes r u entry ∧ History r u t ∧ Computes r u c ∧ Computes r u (fun x => [pol x]) := by
  intro u r
  have input : Fits r u := self _
  have H := identity r u
  obtain ⟨N,A⟩ := fields input (n := n) (v := fun x => pack (i x)
    (joinWords (tape x) (joinWords (target x) (joinWords (entry x)
      (joinWords (record (t x)) (joinWords (c x) [pol x])))))) H
  obtain ⟨J,B⟩ := fields input A
  obtain ⟨Z,D⟩ := words input B
  obtain ⟨V,F⟩ := words input D
  obtain ⟨E,G⟩ := words input F
  obtain ⟨T,L⟩ := words input G
  exact ⟨input,HonestImplementationBits.len input H,N,J,Z,V,E,T,words input L⟩

theorem collect {r n i : X → ℕ} {u tape target entry c : X → Word}
    {t : X → Transcript} {pol : X → Bool} (input : Fits r u)
    (N : Computes r u (digits n)) (J : Computes r u (digits i))
    (Z : Computes r u tape) (V : Computes r u target) (E : Computes r u entry)
    (T : History r u t) (C : Computes r u c) (Pol : Computes r u (fun x => [pol x])) :
    Computes r u (fun x => packet (n x) (i x) (tape x) (target x) (entry x) (t x) (c x) (pol x)) :=
  WordAlgorithmPair.mk input N (WordAlgorithmPair.mk input J
    (WordAlgorithmSlice.join input Z (WordAlgorithmSlice.join input V
      (WordAlgorithmSlice.join input E (WordAlgorithmSlice.join input T
        (WordAlgorithmSlice.join input C Pol))))))

end OwfCommit.TerminalTableInput
