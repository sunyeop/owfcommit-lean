import OwfCommit.Circuits.Control.Defer
import OwfCommit.Circuits.Turing.MathlibTMEquivalence

/-!
# A circuit description before measurement deferral

The generator prints the two widths, the source instruction count and
a framed string per instruction. The classical record addresses are
printed directly. No list of paths or controlled unitary is requested.
-/
namespace OwfCommit.CircuitFeedforward

open CircuitDefer (Program Descriptor Given Uniform counts describe)
open UniformTuringMachine (Polynomial machine_iff)
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmGrowth (self)
open WordAlgorithmPair (pack pair head tail)
open WordAlgorithmJoin (digits)
open WordAlgorithmSlice (joinWords)
open WordAlgorithmSequence (serial)
open WordAlgorithmFields (fields fields_eq nth)
open WordAlgorithmScan (field wrap)
open GateArithmeticTable (room index source extended)
open WordAlgorithmLoop (Range)
open GateStream (encodeStep)

set_option maxHeartbeats 780000
set_option backward.isDefEq.respectTransparency false

def instruction (d : Descriptor) : Message :=
  joinWords [d.quantum] (joinWords [d.extra]
    (pack d.j (pack d.a (pack d.b (serial encodeStep d.code)))))

def body {q s : ℕ} (a : Program q s) :=
  fields (fun i => instruction (describe (a.get i)))

def encode {q s : ℕ} (a : Program q s) : Message :=
  pack q (pack s (pack a.length (body a)))

variable {X : Type} {r : X → ℕ} {u v w : X → Message} {n q s : X → ℕ}
  {d : X → Descriptor} {A : ∀ x, Program (q x) (s x)}

theorem poly_iff (F : Fits r u) : Polynomial r u v ↔ Computes r u v := by
  rw [machine_iff F]
  constructor
  · rintro ⟨M,h⟩
    exact WordAlgorithmInvoke.computes M F (self r) h
  · exact fun h => WordAlgorithmRelease.machine h (fits_of_computes h F)

theorem pair_iff (F : Fits r u) :
    Computes r u (pair n v) ↔ Computes r u (digits n) ∧ Computes r u v := by
  constructor
  · intro h
    have fit := fits_of_computes h F
    exact ⟨h.seq (head fit),h.seq (tail fit)⟩
  · exact fun ⟨a,b⟩ => WordAlgorithmPair.mk F a b

theorem join_iff (F : Fits r u) :
    Computes r u (fun x => joinWords (v x) (w x)) ↔ Computes r u v ∧ Computes r u w := by
  constructor
  · intro h
    obtain ⟨a,b⟩ := WordAlgorithmSlice.split (fits_of_computes h F)
    exact ⟨h.seq a,h.seq b⟩
  · exact fun ⟨a,b⟩ => WordAlgorithmSlice.join F a b

theorem instruction_iff (F : Fits r u) :
    Computes r u (fun x => instruction (d x)) ↔ Given r u d := by
  unfold instruction
  rw [join_iff F,join_iff F]
  change _ ∧ _ ∧ Computes r u (pair (fun x => (d x).j)
    (pair (fun x => (d x).a) (pair (fun x => (d x).b)
      (fun x => serial encodeStep (d x).code)))) ↔ _
  rw [pair_iff F,pair_iff F,pair_iff F]
  exact ⟨fun ⟨j,e,l,a,b,g⟩ => ⟨j,e,l,a,b,g⟩,
    fun h => ⟨h.quantum,h.extra,h.j,h.a,h.b,h.code⟩⟩

theorem body_iff (F : Fits r u) (N : Computes r u (digits (counts A))) :
    Computes r u (fun x => body (A x)) ↔
      Given (source (counts A) r) (extended (counts A) u)
        (fun i => describe ((A i.1).get i.2)) := by
  have B := room F N
  rw [← instruction_iff B]
  constructor
  · intro c
    have t := (tail B).seq (c.restrict (fun i : Range (counts A) => i.1))
    apply (field B t (index F N)).output
    intro i
    have z := nth (fun j => instruction (describe ((A i.1).get j))) [] i.2
    rw [List.append_nil] at z
    exact z
  · intro c
    have a := WordAlgorithmTable.table F N
      (f := fun x i => GraphWire.frame (instruction (describe ((A x).get i)))) (wrap B c)
    exact a.output fun _ => (fields_eq _).symm

theorem encode_iff (F : Fits r u) :
    Polynomial r u (fun x => encode (A x)) ↔ Uniform r u A := by
  rw [poly_iff F]
  change Computes r u (pair q (pair s (pair (counts A) (fun x => body (A x))))) ↔ _
  rw [pair_iff F,pair_iff F,pair_iff F]
  exact ⟨fun ⟨Q,S,N,B⟩ => ⟨Q,S,N,(body_iff F N).mp B⟩,
    fun h => ⟨h.data,h.records,h.count,(body_iff F h.count).mpr h.slot⟩⟩

end OwfCommit.CircuitFeedforward
