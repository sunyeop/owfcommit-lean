import V19GaugeProofSpan

/-! Uniform equality checking with a variable classical register. -/
namespace OwfCommit.V19GaugeProof.Emit

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofMul
open V19RoutineProofFlush V19RoutineProofRelease V19RoutineProofChoose
open V19RoutineProofPredicate (branch)
open V19RoutineProofSum (numEq)
open V19FlowProofPlan (Plan)
open V19ResponderProofData (Serves Access Slots)
open V19ResponderProofLocal (bind constant)
open V19ResponderProofCompose (thenDo transform fixed)
open V19ResponderProofLoop (loop atTick Iterate)
open V19DecodeProofLoad (gatesOf)
open V19DecodeProofList (Commands)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false


open ClassicalInteraction V19FiniteGateSet V19FiniteFlagPhase V19SZKPhaseToggle
open V19RoutineProofSub V19RoutineProofLoop V19RoutineProofBit
open V19RoutineProofList (concatenate)
open V19RoutineProofTable (Given)
open V19RoutineProofSequence (serial)
open V19CircuitProofTable (room lift index)
open V19GateStream (rawStep encodeStep)
open V19DecodeProofLoad (instructions cast_raw)
open V19SelectProofCommands (x cnot one)
open V19OpeningNativeControl (enableWire scratchWire dataWire)

variable {X : Type} {r n q m : X → ℕ} {u : X → Word}
    {s : ∀ i, Fin (n i) ↪ Fin (q i)}


open V19SlotProofCompare (allWires all_distinct flip flipWires program cost check)
open V19SlotProofReport (short)

variable {v : ∀ i, Bits (n i)} {a : X → ℕ}

private theorem selected {α β : Type} (ls : List α) (f : α → Bool) (g : α → β) :
    ls.flatMap (fun i => if f i then [g i] else []) = (ls.filter f).map g := by
  induction ls with
  | nil => rfl
  | cons i ls ih =>
    cases h : f i <;> simp [h,ih]

theorem flip_code (fit : Fits r u) (N : Computes r u (digits n)) (S : Routed r u s)
    (V : Computes r u (fun i => List.ofFn (v i))) :
    Commands r u (fun i => (reversibleWord (flip (s i) (v i))).map rawStep) := by
  have h := room fit N
  have gate := one h (V19SelectProofCommands.x h (f := fun _ => false) (literal h [false])
      (a := fun i : Range n => (s i.1 i.2).val) S)
  have flag := readBit (v := fun i : Range n => v i.1) (i := fun i => i.2) h
    ((V19RoutineProofPair.tail h).seq (V.restrict (fun i : Range n => i.1))) (index fit N)
  have g := V19SelectProofCommands.flat fit N
    (f := fun i j => if v i j then [⟨.x (s i j).val,false⟩] else []) (by
      apply (byBit h flag gate (V19ResponderProofCompose.idle h)).output
      intro i
      cases e : v i.1 i.2 <;> simp [e])
  apply g.output
  intro i
  simp only [selected,V19SlotProofCompare.flip,flipWires,reversibleWord,List.map_map]
  rfl

theorem check_serves (time : ∀ i, cost (n i) ≤ m i) (space : ∀ i, 2 ≤ m i)
    (fit : Fits r u) (N : Computes r u (digits n)) (M : Computes r u (digits m))
    (S : Routed r u s) (V : Computes r u (fun i => List.ofFn (v i)))
    (T : Commands r u (fun i =>
      (V19SlotProofToggle.word (allWires (s i)) (all_distinct _)).map rawStep)) :
    Serves r u (fun i => (check (s i) (v i) (time i) (space i)).plan)
      (fun _ => 1) bitCode := by
  have F := flip_code fit N S V
  have C : Commands r u (fun i => (reversibleWord (program (s i) (v i))).map rawStep) := by
    simp only [program, reversibleWord, List.map_append]
    exact concatenate fit (concatenate fit F T) F
  exact report_serves (L := fun i => program (s i) (v i)) M (number fit 2)
    (fun i => short _ (space i) ((V19SlotProofCompare.length _ _).trans (time i))) C
    (first_decoder (n := fun _ => 1))

theorem check_span (time : ∀ i, cost (n i) ≤ m i) (space : ∀ i, 2 ≤ m i)
    (fit : Fits r u) (Q : Computes r u (digits q)) (N : Computes r u (digits n))
    (M : Computes r u (digits m)) (A : Computes r u (digits a))
    (addr : ∀ i j, (s i j).val = a i + j.val)
    (V : Computes r u (fun i => List.ofFn (v i))) :
    Serves r u (fun i => (check (s i) (v i) (time i) (space i)).plan)
      (fun _ => 1) bitCode :=
  check_serves time space fit N M (affine fit N A addr) V (emit_affine fit Q N A addr)

theorem check_head {c : ∀ i, Fin (n i+1) ↪ Fin (q i)} {b : X → ℕ}
    {w : ∀ i, Bits (n i+1)} (time : ∀ i, cost (n i+1) ≤ m i) (space : ∀ i, 2 ≤ m i)
    (fit : Fits r u) (Q : Computes r u (digits q)) (N : Computes r u (digits n))
    (M : Computes r u (digits m)) (A : Computes r u (digits a)) (B : Computes r u (digits b))
    (head : ∀ i, (c i 0).val = a i) (tail : ∀ i (j : Fin (n i)), (c i j.succ).val = b i + j.val)
    (bound : ∀ i, b i + n i ≤ q i)
    (V : Computes r u (fun i => List.ofFn (w i))) :
    Serves r u (fun i => (check (c i) (w i) (time i) (space i)).plan)
      (fun _ => 1) bitCode := by
  have R := plus fit N (number fit 1)
  have h := room fit R
  have I := index fit R
  have O := number h 1
  have address (i) (j : Fin (n i+1)) :
      (if j.val < 1 then a i else b i + (j.val-1)) = (c i j).val := by
    cases j using Fin.cases
    · exact (head _).symm
    · rename_i x
      simp [tail i x]
  have S : Routed r u c := numEq
    (V19RoutineProofSum.testLt h I O (lift fit R A) (plus h (lift fit R B) (minus h I O)))
    (g := fun i : Range (fun i => n i + 1) => (c i.1 i.2).val) (fun i => address i.1 i.2)
  refine check_serves time space fit R M S V (emit_span fit Q R A B ?_ ?_ S)
  · intro i
    rw [V19SlotProofToggle.controls,allWires,List.finRange_succ]
    simp only [List.map_cons,List.map_map,Function.comp_def, V19OpeningNativeControl.dataWire,
      Fin.val_castAdd,head,tail,Nat.add_sub_cancel, Nat.add_eq_zero_iff,one_ne_zero,and_false,ite_false]
    exact congrArg (List.cons _) (V19PhaseProofTree.addresses _ _)
  · intro i _
    have h := (c i 0).isLt
    rw [head] at h
    exact ⟨h,by simpa using bound i⟩

end
end OwfCommit.V19GaugeProof.Emit
