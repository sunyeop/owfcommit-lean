import OwfCommit.CircuitTheorems

/-! # Native suffix measurements, framed adaptive commands and verifier views -/
namespace OwfCommit.FramedInteractionChecks

open ArgumentReduction ClassicalInteraction RelationExecution
open PrintedCircuit.Static (Family frame Verifier Form Copy)
open PrintedCircuit.Static.Dialogue (Law Stack Adaptive Fixed)
open UniformTuringMachine (Polynomial)
open CircuitContinuation (After Equivalent follow)
open WordAlgorithmCalc (Fits)
open WordAlgorithmJoin (digits)
open CircuitFreshSource (Source)
open AdaptiveVerifier (Input input Active)
open SharedOpeningProgram (Hardware)
open CanonicalCircuit (OWF)
open TranscriptBridge (Event)
open UniformDirectedCompiler (Compiler)
open TranscriptBuffer (Processor)
open TranscriptCircuit (SlotsDecoder)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 470000
set_option maxRecDepth 3000

private def encoded (n : ℕ) (u : Message) := frame (fun _ : Unit => n) (fun _ => u) ()

#guard encoded 0 [] == [false,false]
#guard encoded 2 [false,true] == [true,true,false,true,true,false,false,true]
#guard (encoded 1 [false,true]).length == (encoded 1 [true,false]).length
#guard encoded 1 [false,true] != encoded 1 [true,false]
#guard encoded 2 [] != encoded 0 [false]
#guard (encoded 2 []).length == (encoded 0 [false]).length
#guard CircuitFrames.unpack (encoded 3 [true] ++ [false,false,true]) ==
  (3,[true,false,true,false,false,true])
#guard CircuitFrames.unpack
  (CircuitFrames.unpack (encoded 3 [true] ++ [false,false,true])).2 ==
  (1,[true,false,false,true])

variable {X : Type} {r q : X → ℕ} {u : X → Message}

example (I : Fits r u) (P : Polynomial r (frame r u) (digits q)) (T : Law q) :
    Stack r (frame r u) T ↔ Fixed r (frame r u) T :=
  PrintedCircuit.Static.Dialogue.stack_iff I P T

example (I : Fits r u) (P : Polynomial r (frame r u) (digits q)) (T : Law q) :
    Adaptive r (frame r u) T ↔ Fixed r (frame r u) T :=
  PrintedCircuit.Static.Dialogue.framed_iff I P T

example (c k : ℕ) (T : Law (AdaptiveVerifier.width (c := c) (k := k))) :
    Stack AdaptiveVerifier.size input T ↔
      Fixed AdaptiveVerifier.size (frame AdaptiveVerifier.size input) T :=
  PrintedCircuit.Static.Dialogue.verifier_query_iff c k T

example (F : Family) (v : Message) (p w s : ℕ) (h : p+w+s+2 ≤ F.data v.length)
    (i : Fin (2^w * 2^s)) :
    F.observe h ((FiniteGateSet.basis _).symm (F.liftRow h i)) =
      FreshAncilla.bits (FreshAncilla.results w s i).1 (FreshAncilla.results w s i).2 :=
  F.observe_lift h i

example (B : Source) :
    ∃ C : Copy B, (∀ n i, C.origin.statement n (C.index n i) = B.statement n i) ∧
      (∀ n b, C.origin.mass n b ≠ 0 ↔ ∃ i ∈ (B.law n).support, C.index n i = b) ∧
      (∀ R, B.FalseOnly R ↔ C.origin.FalseOnly R) := by
  obtain ⟨C,h⟩ := Copy.compile B
  exact ⟨C,h.label,h.support,h.false_iff⟩

example (B : Source) (C : Copy B) (h : C.Matches) (n : ℕ) (i : B.Outcome n) :
    C.origin.density n (C.index n i) = (B.law n i).toReal • (B.posterior n i).density :=
  h.retained n i

example (B : Source) (C : Copy B) (h : C.Matches) (n : ℕ) :
    C.origin.install.joint n = B.joint n := h.joint n

example (B : Source) (C : Copy B) (h : C.Matches) (R : Relation)
    (a : B.FalseOnly R) (n : ℕ) :
    (C.origin.generate n ((h.false_iff R).mp a)).law = (B.generate a n).law :=
  h.law _ _ n

example (M : Hardware) (c k : ℕ) :
    ∃ V : Verifier, V.form = .framed ∧
      ∀ y, Equivalent (V.act y) (Verifier.clocked M c k y) := by
  obtain ⟨V,rfl,rfl,g,a⟩ := Verifier.framed_of_program M c k
  exact ⟨V,g,a⟩

example (V : Verifier) :
    ∃ M : Hardware, V.Implements M := ⟨V.adaptive.hardware,V.to_program⟩

example (V : Verifier) (x : V.Domain) (h : V.form = .framed) :
    (V.form.word x).length = AdaptiveVerifier.size x + 2*(input x).length + 2 := by
  rw [h]
  simp only [Form.word,frame,WordAlgorithmPair.pair,WordAlgorithmPair.pack_len]
  omega

example (V : Verifier) (M : Hardware) (h : V.Implements M)
    {R : Relation} (D : Compiler R) (P : BitProtocol)
    (n : ℕ) (Y : TrueSample R) {m : ℕ} (g : List Event → Fin m) :
    PrintedCircuit.Static.actual D V P n Y g =
      Verifier.programActual D P M V.coefficient V.degree n Y g :=
  h.actual_eq D P n Y g

example {R : Relation} {D : Compiler R} {U : Processor} {L : SlotsDecoder U} {P : BitProtocol}
    (a : CircuitTheorems.Argument D L P) (N : Hardware) (c k : ℕ) :
    ∃ (V : Verifier) (M : PrintedCircuit.Static.Machine),
      V.coefficient = c ∧ V.degree = k ∧ V.form = .framed ∧
        V.Implements N ∧ V.Common D L P M := by
  obtain ⟨V,u,v,h,b,_,M,e,_⟩ := a.guarded_verifier N c k
  exact ⟨V,M,u,v,h,b,e⟩

example {d : ℕ → ℕ} {f : FunctionFamily d} (h : OWF f) :
    PrintedCircuit.Static.Bridge := (CircuitTheorems.commitments_and_zk h).ports

end OwfCommit.FramedInteractionChecks
