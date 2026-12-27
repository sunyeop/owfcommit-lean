import OwfCommit.Circuits.Turing.TMReverseFamilies
import OwfCommit.Circuits.Uniform.Network

/-!
# Adaptive interfaces with physical Turing generators

One unary generator can write the complete pair of NAND descriptions.
The interface uses the same gate parser and the same input and output
ports. The equalities concern the whole interface, including malformed
queries, rather than just the probabilities of a final measurement.
-/
namespace OwfCommit.CircuitTMReverse

open CircuitModel (Interface Network Controller boot call machine)
open SharedOpeningProgram (Hardware)
open UniformWordMachine (Result)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmSlice (joinWords)
open WordAlgorithmPair (pack)
set_option backward.isDefEq.respectTransparency false

theorem Uniform.computes {f : ℕ → Word} (h : Uniform f) : Computes id (digits id) f := by
  obtain ⟨M,ok⟩ := h.stack
  exact WordAlgorithmInvoke.computes M (WordAlgorithmJoin.fit.mpr (self _)) (self _) ok

theorem Uniform.of_computes {f : ℕ → Word} (h : Computes id (digits id) f) : Uniform f := by
  have fit : Fits (id : ℕ → ℕ) (digits id) := WordAlgorithmJoin.fit.mpr (self _)
  obtain ⟨M,ok⟩ := WordAlgorithmRelease.machine h (fits_of_computes h fit)
  exact unary_generator (M := M) ok

theorem Uniform.join {f g : ℕ → Word} (h : Uniform f) (j : Uniform g) :
    Uniform (fun n => joinWords (f n) (g n)) :=
  of_computes (WordAlgorithmSlice.join (WordAlgorithmJoin.fit.mpr (self _))
    h.computes j.computes)

theorem uniform_join_iff (f g : ℕ → Word) :
    Uniform (fun n => joinWords (f n) (g n)) ↔ Uniform f ∧ Uniform g := by
  refine ⟨?_,fun ⟨a,b⟩ => a.join b⟩
  intro gen
  have fit : Fits (id : ℕ → ℕ) (digits id) := WordAlgorithmJoin.fit.mpr (self _)
  obtain ⟨l,r⟩ := WordAlgorithmSlice.split (fits_of_computes gen.computes fit)
  exact ⟨Uniform.of_computes (gen.computes.seq l),Uniform.of_computes (gen.computes.seq r)⟩

def ArrayClock.description (D : ArrayClock) (n : ℕ) : Word :=
  pack (D.limit n) (D.layout n).encode

structure ArrayNetwork where
  gates : ArrayClock
  reader : ArrayClock

namespace ArrayNetwork

variable (B : ArrayNetwork)

def description (n : ℕ) : Word := joinWords (B.gates.description n) (B.reader.description n)

theorem uniform : Uniform B.description := B.gates.uniform.join B.reader.uniform

def output (n : ℕ) (w : Word) := (B.gates.run n w).map Result.output

noncomputable def denote : Interface where
  cap := B.reader.limit
  source n := boot (B.gates.limit n) (B.output n (SharedOpeningProgram.Query.source n).encode)
  load n d w := call (B.gates.limit n) d (B.output n w)
  read n w := (B.reader.value n (true::w)).take (B.reader.limit n)
  bound _ _ := List.length_take_le _ _

def ofNetwork (N : Network) : ArrayNetwork :=
  ⟨ArrayClock.ofClock N.gates,ArrayClock.ofClock N.reader⟩

theorem represented : ∃ N : Network, ofNetwork N = B := by
  obtain ⟨G,h⟩ := B.gates.represented
  obtain ⟨R,j⟩ := B.reader.represented
  exact ⟨⟨G,R⟩,by rw [ofNetwork,h,j]⟩

theorem denote_ofNetwork (N : Network) : (ofNetwork N).denote = N.denote := rfl

theorem denote_iff (I : Interface) :
    (∃ B : ArrayNetwork, B.denote = I) ↔ ∃ N : Network, N.denote = I := by
  constructor
  · rintro ⟨D,rfl⟩
    obtain ⟨N,rfl⟩ := D.represented
    exact ⟨N,rfl⟩
  · rintro ⟨N,rfl⟩
    exact ⟨ofNetwork N,rfl⟩

theorem hardware (M : Hardware) :
    ∃ B : ArrayNetwork, B.denote = machine M :=
  ⟨ofNetwork (Network.ofHardware M),Network.hardware_eq M⟩

theorem controller (A : Controller) :
    ∃ B : ArrayNetwork, B.denote = A.denote :=
  ⟨ofNetwork (Network.ofController A),Network.controller_eq A⟩

end ArrayNetwork
end OwfCommit.CircuitTMReverse
