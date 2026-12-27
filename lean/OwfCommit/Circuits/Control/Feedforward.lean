import OwfCommit.Circuits.Control.FeedforwardCode
import OwfCommit.Circuits.Frontier.Channels
import OwfCommit.Circuits.Frontier.Device

/-!
# A single TM0 prints the adaptive source circuit

A second deterministic TM0 reads the classical input and the source
history. Both machines are clocked by the public size and are common
to every branch. In particular, neither takes scratch measurement bits
from the target circuit as an input.
-/
namespace OwfCommit.CircuitFeedforward

open CircuitDefer (Program Uniform Valid Observer Queries Compiled)
open UniformTuringMachine (Polynomial)
open WordAlgorithmCalc (Fits)
open WordAlgorithmGrowth (Poly)
open FrontierCircuit (Device)
open CircuitModel (Network)
open SharedOpeningProgram (Hardware)
open WordAlgorithmFlush (fits_of_computes)

set_option maxHeartbeats 790000
set_option backward.isDefEq.respectTransparency false

variable {X : Type}

def Generated (r : X → ℕ) (u : X → Message) {q s : X → ℕ}
    (A : ∀ x, Program (q x) (s x)) (out : ∀ x, Bits (s x) → Message) : Prop :=
  Polynomial r u (fun x => encode (A x)) ∧
    Polynomial (fun i : Queries s => r i.1) (fun i => u i.1 ++ List.ofFn i.2)
      (fun i => out i.1 i.2)

variable {r : X → ℕ} {u : X → Message} {q s : X → ℕ}
  {A : ∀ x, Program (q x) (s x)} {out : ∀ x, Bits (s x) → Message}

theorem query_fit (h : Fits r u) (U : Uniform r u A) :
    Fits (fun i : Queries s => r i.1) (fun i => u i.1 ++ List.ofFn i.2) := by
  apply ((Poly.add h (WordAlgorithmJoin.size h U.records)).restrict
    (fun i : Queries s => i.1)).mono
  intro i
  simp

theorem generated_iff (h : Fits r u) :
    Generated r u A out ↔ Uniform r u A ∧ Observer r u out := by
  rw [Generated,encode_iff h]
  exact and_congr_right fun U => poly_iff (query_fit h U)

theorem Generated.bound (g : Generated r u A out) (h : Fits r u) :
    Poly (fun i : Queries s => r i.1) (fun i => (out i.1 i.2).length) := by
  obtain ⟨U,O⟩ := (generated_iff h).mp g
  exact fits_of_computes O (query_fit h U)

theorem Generated.compile (g : Generated r u A out) (h : Fits r u)
    (valid : ∀ x, Valid (A x)) :
    ∃ M : Hardware, Compiled r u A valid out M ∧
      CircuitDefer.Exact r u A valid out (Device.ofNetwork (Network.ofHardware M)).denote := by
  obtain ⟨U,O⟩ := (generated_iff h).mp g
  obtain ⟨M,ok⟩ := CircuitDefer.compile_uniform U h valid O
  exact ⟨M,ok,by rw [Device.hardware]; exact ok.stack⟩

end OwfCommit.CircuitFeedforward
