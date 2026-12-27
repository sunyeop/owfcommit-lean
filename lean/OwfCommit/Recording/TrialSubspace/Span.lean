import OwfCommit.Recording.TrialSubspace.Words

/-! Generate both the blank-register check and the comparison with a
classical pattern. The same reversible borrowed-wire routine handles the
multi-controlled target in either word. -/
namespace OwfCommit.TrialSubspace.Emit

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmFlush WordAlgorithmRelease WordAlgorithmChoose
open WordAlgorithmPredicate (branch)
open WordAlgorithmSum (numEq)
open MeasuredProgramPlan (Plan)
open ResponseSamplerData (Serves Access Slots)
open ResponseSamplerLocal (bind constant)
open ResponseSamplerCompose (thenDo transform fixed)
open ResponseSamplerLoop (loop atTick Iterate)
open VerifierInputLoad (gatesOf)
open VerifierInputList (Commands)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false


open ClassicalInteraction FiniteGateSet FiniteFlagPhase SZKPhaseToggle
open WordAlgorithmSub WordAlgorithmLoop WordAlgorithmBit
open WordAlgorithmList (concatenate)
open WordAlgorithmTable (Given)
open WordAlgorithmSequence (serial)
open GateArithmeticTable (room lift index)
open GateStream (rawStep encodeStep)
open VerifierInputLoad (instructions cast_raw)
open GateStreamCodeCommands (x cnot one)
open OpeningNativeControl (enableWire scratchWire dataWire)

variable {X : Type} {r n q m : X → ℕ} {u : X → Word}
    {s : ∀ i, Fin (n i) ↪ Fin (q i)}


open TrialWireToggle (controls toggles separate)
open TrialWireCompare (allWires all_distinct flip flipWires program cost check)
open TrialWireLayout (wires wires_nodup)
open RewindCompilerTree (Node)
open ArgumentImplementationBorrow (Arguments generate)
open WordAlgorithmPredicate (natEq)

abbrev Fields (r : X → ℕ) (u : X → Word) (w : ∀ i, List (Fin (q i))) :=
  Commands r u (fun i => (reversibleWord ((controls (w i)).map xToggle)).map rawStep)

private theorem emit_all (fit : Fits r u) (N : Computes r u (digits n)) (S : Routed r u s) :
    Fields r u (fun i => allWires (s i)) := by
  have h := room fit N
  have A := GateStreamCodeCommands.x h (a := fun i : Range n => (s i.1 i.2).val)
    (f := fun _ => false) (literal h [false]) S
  have T := WordAlgorithmData.vector (e := fun _ => encodeStep)
    (b := fun i j => (⟨.x (s i j).val,false⟩ : RawStep)) fit N A
  apply T.output
  intro i
  simp only [reversibleWord, controls, allWires, List.map_map, List.ofFn_eq_map]
  rfl

theorem emit_toggle {w : ∀ i, List (Fin (q i))} (h : ∀ i, (w i).Nodup)
    (fit : Fits r u) (F : Fields r u w)
    (B : Commands r u (fun i => (reversibleWord
      (borrowed (controls (w i)) (enableWire (q i)) (scratchWire (q i))
        (separate (w i) (h i)))).map rawStep)) :
    Commands r u (fun i => (TrialWireToggle.word (w i) (h i)).map rawStep) := by
  simp only [TrialWireToggle.word,reversibleWord,toggles,List.map_append]
  exact concatenate fit (concatenate fit F B) F

variable {a b : X → ℕ}

private theorem empty_word {q : ℕ} (t : List (Fin (q+2)))
    (h : (enableWire q :: scratchWire q :: t).Nodup) (e : t = []) :
    (reversibleWord (borrowed t (enableWire q) (scratchWire q) h)).map rawStep =
      [⟨.x q,false⟩] := by
  subst t
  rw [borrowed, dite_eq_left (by simp : ([] : List (Fin (q+2))).length ≤ 2)]
  rfl

theorem emit_span (fit : Fits r u) (Q : Computes r u (digits q)) (N : Computes r u (digits n))
    (A : Computes r u (digits a)) (B : Computes r u (digits b))
    (indices : ∀ i, (controls (allWires (s i))).map Fin.val =
      if n i = 0 then [] else a i :: List.range' (b i) (n i - 1))
    (bounds : ∀ i, n i ≠ 0 → a i < q i ∧ b i + (n i - 1) ≤ q i)
    (S : Routed r u s) :
    Commands r u (fun i => (TrialWireToggle.word (allWires (s i)) (all_distinct _)).map rawStep) := by
  apply emit_toggle (fun i => all_distinct (s i)) fit (emit_all fit N S)
  apply branch fit (natEq fit N (number fit 0))
  · let z := fun i : {i // n i = 0} => i.val
    apply ((GateStreamCodeCommands.one fit
      (GateStreamCodeCommands.x fit (f := fun _ => false) (literal fit [false]) Q)).restrict z).output
    intro i
    have e : (controls (allWires (s i.val))) = [] := by
      have h := indices i.val
      simpa [i.property] using h
    exact congrArg (serial encodeStep) (empty_word _ _ e).symm
  · let y := fun i : {i // ¬ n i = 0} => i.val
    let tree := fun i => Node.mk (a i) (b i) (n i - 1) (q i) (q i + 1)
    have H : Arguments r u tree := ⟨A, B, minus fit N (number fit 1), Q, plus fit Q (number fit 1)⟩
    have R : Arguments (fun i => r (y i)) (fun i => u (y i)) (fun i => tree (y i)) :=
      ⟨H.head.restrict y,H.start.restrict y,H.count.restrict y,H.target.restrict y,H.spare.restrict y⟩
    refine generate (fun i => controls (allWires (s (y i)))) (fun i => enableWire (q (y i)))
      (fun i => scratchWire (q (y i))) (fun i => separate _ (all_distinct _))
      (fit.restrict y) ((plus fit Q (number fit 2)).restrict y) R ?_ ?_ (fun _ => rfl) (fun _ => rfl)
    · intro i
      have h := bounds (y i) i.property
      simp only [tree, Node.Fits]
      omega
    · intro i
      rw [indices, ite_eq_right (show n (y i) ≠ 0 from i.property)]
      rfl

theorem affine (fit : Fits r u) (N : Computes r u (digits n)) (A : Computes r u (digits a))
    (addr : ∀ i j, (s i j).val = a i + j.val) : Routed r u s :=
  numEq (plus (room fit N) (lift fit N A) (index fit N))
    (g := fun i : Range n => (s i.1 i.2).val) (fun i => (addr i.1 i.2).symm)

theorem emit_affine (fit : Fits r u) (Q : Computes r u (digits q)) (N : Computes r u (digits n))
    (A : Computes r u (digits a)) (addr : ∀ i j, (s i j).val = a i + j.val) :
    Commands r u (fun i => (TrialWireToggle.word (allWires (s i)) (all_distinct _)).map rawStep) := by
  refine emit_span fit Q N A (plus fit A (number fit 1)) ?_ ?_ (affine fit N A addr)
  · intro i
    rw [controls, allWires, List.map_map, List.map_map]
    have e : ((Fin.val ∘ dataWire) ∘ s i) = fun j => a i + j.val := funext (addr i)
    rw [e, RewindCompilerTree.addresses]
    cases n i with
    | zero => rfl
    | succ t => rw [List.range'_succ]; rfl
  · intro i pos
    let l : Fin (n i) := ⟨n i-1,by omega⟩
    have e := (s i l).isLt
    rw [addr] at e
    have : l.val = n i - 1 := rfl
    omega

end
end OwfCommit.TrialSubspace.Emit
