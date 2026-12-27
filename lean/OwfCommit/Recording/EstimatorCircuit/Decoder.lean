import OwfCommit.Recording.TrialSubspace.Toggle
import OwfCommit.Recording.TrialSubspace.Install
import OwfCommit.Simulation.Randomness.InitCommands




/-! The final fallback measures the register and writes a uniform
sample into the encoded input subspace. Each record used by the
controller is a list of qubits, so no unary basis index is needed. -/
namespace OwfCommit.TrialSubspace
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmFlush WordAlgorithmRelease WordAlgorithmChoose
open WordAlgorithmPredicate (natLt iteWord)
open WordAlgorithmBit WordAlgorithmSub
open GateArithmeticPacket (cat)
open ResponseSamplerData (Serves Access Slots)
open ResponseSamplerLocal (bind constant)
open ResponseSamplerCompose (thenDo transform fixed)
open WordAlgorithmLoop (Range)
open WordAlgorithmTable (Given)
open GateArithmeticTable (room lift index)
open WordAlgorithmSequence (serial)
open VerifierInputList (Commands)
open GateStream (rawStep encodeStep)
open FiniteFlagPhase (reversibleWord)
open FiniteGateSet (basis)
open TrialWireReport (word state short)
open TrialSubspace.Emit
open private OwfCommit.TrialSubspace.flipBit OwfCommit.TrialSubspace.writeCode
  OwfCommit.TrialSubspace.write_size from OwfCommit.Recording.TrialSubspace.Uniform
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r p q k : X → ℕ} {u : X → Word}

def registerBits {X : Type} {q : X → ℕ} (x : X) (i : Fin (2^q x)) : Word :=
  List.ofFn ((basis (q x)).symm i)

theorem measure_serves (hq : ∀ x, q x ≤ k x) (fit : Fits r u)
    (Q : Computes r u (digits q)) (K : Computes r u (digits k)) :
    Serves r u (fun x => (measureAll (hq x)).plan) (fun _ => 1) registerBits := by
  apply read_serves (s := fun x => Function.Embedding.refl (Fin (q x)))
    (decode := fun x => basis (q x)) hq fit Q Q K (index fit Q)
  intro Y s v a w H code
  simpa [registerBits] using code

theorem random_serves (hp : ∀ x, p x ≤ k x) (fit : Fits r u)
    (P : Computes r u (digits p)) (Q : Computes r u (digits q)) (K : Computes r u (digits k)) :
    Serves r u (fun x => (randomRun (q x) (hp x)).plan) (fun _ => 1) registerBits := by
  constructor
  · intro Y t v a h H T lt
    have C := SimulatorCoinsInitCommands.commands fit (plus fit Q P) Q (literal fit []) P
    apply (H.get C).output
    intro i
    exact congrArg (serial encodeStep)
      (VerifierInputLoad.cast_raw (pow_add 2 (q (a i)) (p (a i)))
        (SimulatorCoinsInit.init (q (a i)+p (a i)) (q (a i)) [] (p (a i)))).symm
  · intro Y t v a h H T _
    have M := H.get K
    have N := H.get P
    have B := (WordAlgorithmSlice.take H.fit (cat H.fit T.data (uniformBits H.fit M false)) M).output
      (w := fun i => List.ofFn ((h i).headD fun _ => false)) (fun _ => ProverInitializationTape.bytes_head _)
    apply (WordAlgorithmSlice.take H.fit (cat H.fit B (uniformBits H.fit N false)) N).output
    intro i
    rw [ProverInitializationTape.padded]
    change _ = List.ofFn ((basis _).symm (basis _ _))
    rw [Equiv.symm_apply_apply]
    rfl

theorem write_serves {a b : ∀ x, Fin (2^q x)} (hq : ∀ x, q x ≤ k x) (fit : Fits r u)
    (Q : Computes r u (digits q)) (K : Computes r u (digits k))
    (A : Computes r u (fun x => registerBits (q := q) x (a x)))
    (B : Computes r u (fun x => registerBits (q := q) x (b x))) :
    Serves r u (fun x => (writeRun (a x) (b x) (hq x)).plan)
      (fun _ => 1) unitCode := by
  let v (i : X) (j : Fin (q i)) := state (a i) j != state (b i) j
  have V : Computes r u (fun i => List.ofFn (v i)) := by
    apply (xorWords (f := fun i => state (a i)) (g := fun i => state (b i)) fit A B).output
    intro i
    apply congrArg List.ofFn
    funext j
    unfold v
    cases state (a i) j <;> cases state (b i) j <;> rfl
  have F := flip_code (s := fun i => Function.Embedding.refl (Fin (q i))) fit Q (index fit Q) V
  let L := fun i => OwfCommit.TrialSubspace.writeCode (state (a i)) (state (b i))
  have C : Commands r u (fun i => (reversibleWord (L i)).map rawStep) := by
    apply F.output
    intro i
    simp only [L,OwfCommit.TrialSubspace.writeCode,TrialWireCompare.flip,
      TrialWireCompare.flipWires,reversibleWord,List.map_map]
    rfl
  exact report_serves (L := L) (decode := fun _ _ => ()) K (number fit 0)
    (fun i => short _ (Nat.zero_le _) ((OwfCommit.TrialSubspace.write_size _ _).trans (hq i)))
    C (fun _ _ H _ => literal H.fit [])

variable {e₀ : ∀ x, Fin (2^p x) ↪ Fin (2^q x)}
    (hp : ∀ x, p x ≤ k x) (hq : ∀ x, q x ≤ k x) (fit : Fits r u)
    (P : Computes r u (digits p)) (Q : Computes r u (digits q)) (K : Computes r u (digits k))
    (E : Decoder r u (fun x v => (basis (q x)).symm (e₀ x (basis (p x) v)))
      (fun _ b => List.ofFn b))

include fit P Q K E

theorem reset_serves :
    Serves r u (fun x => (uniformReset (e₀ x) (hp x) (hq x)).plan)
      (fun _ => 3) unitCode := by
  apply seq_serves (m := fun _ => 2)
    (fun x a => seq (randomRun (q x) (hp x)) fun b => writeRun a (e₀ x b) (hq x))
    (measure_serves hq fit Q K) K (number fit 1)
  intro Y s v a j H A
  apply seq_serves (m := fun _ => 1)
    (fun i b => writeRun (j i) (e₀ (a i) b) (hq (a i)))
    ((random_serves hp fit P Q K).pull H) (H.get K) (number H.fit 1)
  intro Z t l b z G B
  refine write_serves (fun i => hq (a (b i))) G.fit (G.get (H.get Q)) (G.get (H.get K))
    (G.get A) ?_
  have T := E (a ∘ b) (fun i => (basis _).symm (z i)) (H.trans G) B
  simpa [registerBits] using T

variable {R W : ∀ x, Run Unit (2^q x) (k x) 1} {M : ∀ x, Run Bool (2^q x) (k x) 1}

omit fit P Q K E in
private theorem choose_reset {d : X → ℕ} {b : X → Bool} {U : ∀ x, Run Unit (d x) (k x) 3}
    (_input : Fits r u) (B : Computes r u (fun x => [b x]))
    (S : Serves r u (fun x => (U x).plan) (fun _ => 3) unitCode) :
    Serves r u (fun x => (if b x then idle () else U x).plan) (fun _ => 3) unitCode := by
  constructor
  · intro Y t v a h H T lt
    apply (byBit H.fit (H.get B) (ResponseSamplerCompose.idle H.fit)
      (S.command a h H T lt)).output
    intro y
    cases e : b (a y) <;> simp only [e,Bool.false_eq_true,ite_false,ite_true]
    rfl
  · intro Y t v a h H T eq
    exact literal H.fit []

theorem decoder_serves
    (U : Serves r u (fun x => (R x).plan) (fun _ => 1) unitCode)
    (T : Serves r u (fun x => (M x).plan) (fun _ => 1) bitCode)
    (V : Serves r u (fun x => (W x).plan) (fun _ => 1) unitCode) :
    Serves r u (fun x => (decoder (e₀ x) (hp x) (hq x) (R x) (M x) (W x)).plan)
      (fun _ => 6) unitCode := by
  let X₀ := fun x => uniformReset (e₀ x) (hp x) (hq x)
  have S := reset_serves hp hq fit P Q K E
  apply seq_serves (m := fun _ => 5)
    (fun x _ => seq (M x) fun b => seq (W x) fun _ => if b then idle () else X₀ x)
    U K (number fit 1)
  intro Y t v a _ H _
  apply seq_serves (m := fun _ => 4)
    (fun i b => seq (W (a i)) fun _ => if b then idle () else X₀ (a i))
    (T.pull H) (H.get K) (number H.fit 1)
  intro Z s w j b G B
  let f := H.trans G
  apply seq_serves (m := fun _ => 3)
    (fun i _ => if b i then idle () else X₀ (a (j i))) (V.pull f) (f.get K) (number G.fit 1)
  intro Z' s' w' l _ F _
  exact choose_reset (b := fun i => b (l i)) (U := fun i => X₀ (a (j (l i))))
    F.fit (F.get B) (S.pull (f.trans F))

end
end OwfCommit.TrialSubspace
