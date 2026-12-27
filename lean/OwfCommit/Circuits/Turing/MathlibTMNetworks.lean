import OwfCommit.Circuits.Turing.MathlibTMEquivalence
import OwfCommit.Circuits.Turing.TMReverse

/-!
# A Mathlib TM0 as the circuit generator

The query and the measurement record enter only after the two layouts
have been written. The generator receives `n` unary ones and must produce
the input limits as well as the wiring. A single table works for all `n`.
-/
namespace OwfCommit.UniformTuringMachine

open CircuitTMReverse (Word ArrayNetwork uniform_join_iff unary_generator)
open CircuitBoolean (Clock Layout)
open CircuitModel (Network Interface boot call)
open CircuitSelector (Source Tables)
open WordAlgorithmPair (pack)
open WordAlgorithmSlice (joinWords)
open UniformWordMachine (Result)
open SharedOpeningProgram (Hardware)
open StackProgramUnary (ones)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000
set_option maxRecDepth 2500

theorem layout_iff (f : Word → Word) :
    (∃ L : ∀ n, Layout n, Polynomial id ones (fun n => (L n).encode) ∧
      ∀ w, CircuitNP.decode ((L w.length).run w) = f w) ↔ Polynomial List.length id f := by
  rw [direct_iff]
  exact ⟨fun ⟨L,p,eq⟩ => ⟨L,p.unary,eq⟩,
    fun ⟨L,u,eq⟩ => ⟨L,(unary_iff _).mpr u,eq⟩⟩

/-- Raw data of a layout family, with no generator or uniformity fields. -/
structure PortLayout where
  limit : ℕ → ℕ
  layout : ∀ n, Layout (limit n+1)

namespace PortLayout

def data (C : Clock) : PortLayout := ⟨C.limit,C.layout⟩

def description (G : PortLayout) (n : ℕ) := pack (G.limit n) (G.layout n).encode

def run (G : PortLayout) (n : ℕ) (w : Word) :=
  Clock.read (CircuitNP.decode ((G.layout n).run (Clock.pad (G.limit n) w)))

theorem represented (G : PortLayout) (h : Polynomial id ones G.description) :
    ∃ C : Clock, data C = G := by
  obtain ⟨M,ok⟩ := h.unary.stack
  exact ⟨⟨G.limit,G.layout,M,ok⟩,rfl⟩

end PortLayout

open PortLayout (data)

def description (G R : PortLayout) (n : ℕ) :=
  joinWords (G.description n) (R.description n)

def interface (G R : PortLayout) : Interface where
  cap := R.limit
  source n := boot (G.limit n)
    ((G.run n (SharedOpeningProgram.Query.source n).encode).map Result.output)
  load n d w := call (G.limit n) d ((G.run n w).map Result.output)
  read n w := (((R.run n (true::w)).map Result.output).getD []).take (R.limit n)
  bound _ _ := List.length_take_le _ _

theorem data_interface (N : Network) :
    interface (data N.gates) (data N.reader) = N.denote := rfl

theorem generated (N : Network) :
    Polynomial id ones (description (data N.gates) (data N.reader)) :=
  (unary_iff _).mpr (ArrayNetwork.ofNetwork N).uniform

/-- Equality includes the two limits and every NAND net, before
evaluating the network on an input or a measurement record. -/
theorem network_iff (G R : PortLayout) :
    Polynomial id ones (description G R) ↔
      ∃ N : Network, data N.gates = G ∧ data N.reader = R := by
  constructor
  · intro p
    obtain ⟨g,r⟩ := (uniform_join_iff G.description R.description).mp p.unary
    obtain ⟨A,a⟩ := G.represented ((unary_iff _).mpr g)
    obtain ⟨B,b⟩ := R.represented ((unary_iff _).mpr r)
    exact ⟨⟨A,B⟩,a,b⟩
  · rintro ⟨N,rfl,rfl⟩
    exact generated N

theorem interface_iff (I : Interface) :
    (∃ G R, Polynomial id ones (description G R) ∧ interface G R = I) ↔
      ∃ N : Network, N.denote = I := by
  constructor
  · rintro ⟨G,R,p,rfl⟩
    obtain ⟨N,rfl,rfl⟩ := (network_iff G R).mp p
    exact ⟨N,rfl⟩
  · rintro ⟨N,rfl⟩
    exact ⟨_,_,generated N,rfl⟩

theorem hardware (M : Hardware) :
    ∃ G R, Polynomial id ones (description G R) ∧
      interface G R = CircuitModel.machine M :=
  (interface_iff _).mpr ⟨Network.ofHardware M,Network.hardware_eq M⟩

/-- The four classical selector arrays and the observer layout can
likewise be generated together by a single Mathlib machine. -/
theorem selectors (N : Network) :
    ∃ (T : Tables) (H : T.Implements (Source.network N)),
      H.replace N.denote = N.denote ∧
      Polynomial id ones (fun n => joinWords (Tables.layout (Source.network N) T.boot T.call n)
        ((data N.reader).description n)) := by
  obtain ⟨T,H,eq⟩ := CircuitSelector.network N
  exact ⟨T,H,eq,(unary_iff _).mpr
    ((unary_generator H.generated).join (ArrayNetwork.ofNetwork N).reader.uniform)⟩

theorem simulator_layouts (D : CircuitSimulatorDriver.Driver) :
    Polynomial id ones (fun n => joinWords (D.shape.layout n).encode (D.enable.layout n).encode) :=
  (unary_iff _).mpr (CircuitTMReverse.simulator_layouts D)

end
end OwfCommit.UniformTuringMachine
