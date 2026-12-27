import OwfCommit.Simulation.VerifierInput.Block
import OwfCommit.Machines.WordAlgorithms.Total
import OwfCommit.Circuits.GateLists.Gates

/-!
# Reading a classical enable bit from a serialized gate list

The query names one time slot, one addressed local gate and its direction.
The scan has a total meaning on every binary string. Beyond the last command
the selected field is empty, so no physical gate is enabled.
-/
namespace OwfCommit.CircuitSimulatorMask

open StackProgramCode WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits)
open WordAlgorithmPair (pack)
open WordAlgorithmFrame (leading value)
open WordAlgorithmScan (skip field prefixLen)
open WordAlgorithmSlice (joinWords)
open WordAlgorithmSequence (serial chunk)
open VerifierInputField (after after_pack peek peek_ok)
open VerifierInputWalk (Steps)
open VerifierInputList (Commands)
open FiniteGateSet
open CircuitGates (Circuit place place_active)
open GateStream (encodeStep rawStep)
open SimulatorCost (Step)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

def test (data : Message) (i : ℕ) (slot : Message) : Bool :=
  decide (value (skip (after data) i) = slot)

private theorem encode_ne (s : RawStep) : encodeStep s ≠ [] := by
  obtain ⟨g,b⟩ := s
  cases g <;> exact List.cons_ne_nil _ _

private theorem code_injective {q : ℕ} :
    Function.Injective (fun s : Step gates (2^q) => encodeStep (rawStep s)) := by
  intro a b h
  have eq := congrArg (fun w => decodeStep q (peek (w ++ []))) h
  simpa only [peek_ok,GateStream.decodeStep_rawStep,Option.some.injEq] using eq

theorem test_iff {q : ℕ} (L : Steps q) (i : ℕ) (g : Local q) (b : Bool) :
    test (serial encodeStep (L.map rawStep)) i (encodeStep ⟨g.raw,b⟩) = true ↔
      L[i]? = some (stepOf g b) := by
  rw [test,decide_eq_true_eq,serial,after_pack]
  by_cases h : i < L.length
  · have hi : i < (L.map rawStep).length := by simpa using h
    rw [WordAlgorithmSequence.nth encodeStep (L.map rawStep) ⟨i,hi⟩,
      List.get_eq_getElem,List.getElem_map,List.getElem?_eq_getElem h,Option.some.injEq]
    exact (code_injective (q := q)).eq_iff (a := L[i]) (b := stepOf g b)
  · have he : (L.map rawStep).length ≤ i := by simpa using Nat.le_of_not_lt h
    rw [WordAlgorithmSequence.skip_drop,List.drop_eq_nil_of_le he,
      List.getElem?_eq_none (Nat.le_of_not_lt h)]
    change [] = encodeStep ⟨g.raw,b⟩ ↔ none = some (stepOf g b)
    simp [Ne.symm (encode_ne ⟨g.raw,b⟩)]

variable {X : Type} {r i : X → ℕ} {u slot : X → Word} {l : X → List RawStep}

theorem compute (input : Fits r u) (L : Commands r u l) (I : Computes r u (digits i))
    (S : Computes r u slot) :
    Computes r u (fun x => [test (serial encodeStep (l x)) (i x) (slot x)]) :=
  WordAlgorithmEqual.words input (field input (VerifierInputField.suffix input L) I) S

theorem test_eq {q : ℕ} (t : ℕ) (L : Steps q) (k : Fin t) (g : Local q) (b : Bool) :
    test (serial encodeStep (L.map rawStep)) k.val (encodeStep ⟨g.raw,b⟩) =
      (place t L).enabled k g b := by
  rw [Bool.eq_iff_iff,test_iff,place_active]

/-- The input and location may themselves be intermediate results of a
polynomial-time calculation. The public size must stay polynomial. -/
def Access {q : X → ℕ} (r : X → ℕ) (u : X → Word) (C : ∀ x, Circuit (q x)) : Prop :=
  ∀ {Y : Type} (f : Y → X) {p : Y → ℕ} {v : Y → Word}
    (k : ∀ y, Fin (C (f y)).depth) (g : ∀ y, Local (q (f y))) (b : Y → Bool),
    Fits p v → Poly p (r ∘ f) → Computes p v (u ∘ f) →
    Computes p v (digits fun y => (k y).val) →
    Computes p v (fun y => encodeStep ⟨(g y).raw,b y⟩) →
    Computes p v (fun y => [(C (f y)).enabled (k y) (g y) (b y)])

theorem access_of_commands {q : X → ℕ} {w : ∀ x, Steps (q x)} (t : X → ℕ)
    (L : Commands r u (fun x => (w x).map rawStep)) :
    Access r u (fun x => place (t x) (w x)) := by
  intro Y f p v k g b input poly pub index gate
  have code : Commands p v (fun y => (w (f y)).map rawStep) :=
    pub.seq ((L.restrict f).raise poly)
  exact (compute input code index gate).output fun y =>
    congrArg (fun a => [a]) (test_eq _ _ (k y) (g y) (b y))

/-- A machine correct on the specified inputs can be clocked on all words
of a given length. Outside the specified domain, timeout yields the empty
word. The compiled function does not need a domain-membership oracle. -/
theorem total {v : X → Word}
    (H : Computes (fun x => (u x).length) u v) :
    ∃ f : Message → Message, Computes List.length id f ∧ ∀ x, f (u x) = v x := by
  have fits : Fits (fun x => (u x).length) u := self _
  obtain ⟨M,hM⟩ := WordAlgorithmRelease.machine H
    (WordAlgorithmFlush.fits_of_computes H fits)
  have all : Fits List.length (id : Message → Message) := self _
  refine ⟨_,(WordAlgorithmTotal.machine all M (identity _ _)
    (WordAlgorithmLength.length all)).2.1,?_⟩
  intro x
  obtain ⟨o,run,out⟩ := hM x
  simp only [id,WordAlgorithmTotal.output,run,Option.map_some,Option.getD_some,out]

/-- A unary time slot and a length-delimited public input precede the
description of the local gate. -/
def request (w : Message) (k : ℕ) {q : ℕ} (g : Local q) (b : Bool) : Message :=
  pack k (joinWords w (encodeStep ⟨g.raw,b⟩))

theorem request_length (w : Message) (k : ℕ) {q : ℕ} (g : Local q) (b : Bool) :
    (request w k g b).length ≤ k + 2*w.length + 3*q + 6 := by
  have size (i : Fin q) : (GateStream.unary i.val).length ≤ q := by
    simp only [GateStream.unary,List.length_append,List.length_replicate,List.length_singleton]
    exact i.isLt
  rw [request,WordAlgorithmPair.pack_len,WordAlgorithmSlice.joinedLen]
  cases g with
  | h i | t i | x i =>
    have bound := size i
    change k + (w.length + (w.length + (_ :: _ :: _ :: b ::
      (GateStream.unary i.val ++ [])).length + 1) + 1) ≤ _
    simp only [List.length_cons,List.append_nil]
    omega
  | cnot a i _ =>
    have h₁ := size a
    have h₂ := size i
    change k + (w.length + (w.length + (_ :: _ :: _ :: b ::
      (GateStream.unary a.val ++ (GateStream.unary i.val ++ []))).length + 1) + 1) ≤ _
    simp only [List.length_cons,List.append_nil,List.length_append] at *
    omega
  | toffoli a c i _ _ _ =>
    have h₁ := size a
    have h₂ := size c
    have h₃ := size i
    change k + (w.length + (w.length + (_ :: _ :: _ :: b ::
      (GateStream.unary a.val ++ (GateStream.unary c.val ++
        (GateStream.unary i.val ++ [])))).length + 1) + 1) ≤ _
    simp only [List.length_cons,List.append_nil,List.length_append] at *
    omega

/-- Padded and out-of-range layer numbers are allowed. -/
theorem lookup {q : X → ℕ} {w : ∀ x, Steps (q x)}
    (L : Commands (fun x => (u x).length) u (fun x => (w x).map rawStep)) :
    ∃ f : Message → Message, Computes List.length id f ∧
      ∀ x (k : ℕ) (g : Local (q x)) (b : Bool),
        f (request (u x) k g b) =
          [test (serial encodeStep ((w x).map rawStep)) k (encodeStep ⟨g.raw,b⟩)] := by
  obtain ⟨generator,gen,correct⟩ := total L
  have all : Fits List.length (id : Message → Message) := self _
  have tail := VerifierInputField.suffix all (identity _ _)
  obtain ⟨pub,address,_⟩ := WordAlgorithmScan.read all tail
  have stream := pub.seq ((gen.restrict (fun v => value (after v))).raise
    (WordAlgorithmFlush.fits_of_computes pub all))
  have cmd := field all (VerifierInputField.suffix all stream) (prefixLen all (identity _ _))
  refine ⟨_,WordAlgorithmEqual.words all cmd address,?_⟩
  intro x k g b
  have split : joinWords (u x) (encodeStep ⟨g.raw,b⟩) =
      GraphWire.frame (u x) ++ encodeStep ⟨g.raw,b⟩ := by
    simp [joinWords,pack,GraphWire.frame,StackProgramUnary.ones,List.append_assoc]
  simp only [id,request,after_pack,WordAlgorithmFrame.leading_pack,split,
    WordAlgorithmScan.left,WordAlgorithmScan.right,correct,test]

theorem placed_lookup {q t : X → ℕ} {w : ∀ x, Steps (q x)}
    (L : Commands (fun x => (u x).length) u (fun x => (w x).map rawStep)) :
    ∃ f : Message → Message, Computes List.length id f ∧
      ∀ x (k : Fin (t x)) (g : Local (q x)) (b : Bool),
        f (request (u x) k.val g b) = [(place (t x) (w x)).enabled k g b] := by
  obtain ⟨f,F,H⟩ := lookup (w := w) L
  exact ⟨f,F,fun x k g b => (H x k.val g b).trans
    (congrArg (fun a => [a]) (test_eq _ _ k g b))⟩

end OwfCommit.CircuitSimulatorMask
