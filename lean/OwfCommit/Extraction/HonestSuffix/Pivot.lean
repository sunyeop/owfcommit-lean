import OwfCommit.Extraction.HonestSuffix.Code

/-! Both exchanges of a pivot can be generated after reading the
preceding report. The failed prompt branch issues no further gates. -/
namespace OwfCommit.HonestSuffixPivot

open ClassicalInteraction
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin
open WordAlgorithmRelease (literal)
open WordAlgorithmTrace (record)
open WordAlgorithmHistory (History)
open GateArithmeticPacket (cat)
open WordAlgorithmScan (wrap project)
open ResponseSamplerData (Access Serves)
open ResponseSamplerOption (encode byCode)
open HonestSuffixBit (Coord Sent single)
open GraphWire (frame)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open SenderMachine (Program)
open ResponseSamplerCompose (thenDo transform)
open ResponseSamplerOption (failed)
open HonestSuffixCode (Point Report point cell entry payload)
open HonestSuffixBit (relay exchange after pivot)

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (A : Program)
    {X : Type} {r n k j offset pos m w : X → ℕ} {u v : X → Word} {q : X → Point}

local notation "valid₀" => (ExchangeGrammar.rule I.wire f).valid
local notation "send₀" => SenderCircuitPlan.send A

include hf C W

theorem first {shape : Message → Bool} (input : Fits r u) (N : Computes r u (digits n))
    (K : Computes r u (digits k)) (J : Computes r u (digits j))
    (Q : Computes r u (fun x => point (q x))) (V : Computes r u v)
    (S : HonestSuffixCode.Shape shape) :
    Serves r u (fun x => exchange (send₀ (n x) (k x)) (valid₀ (n x)) (j x) (q x) (v x) shape)
      (fun _ => 1) (fun _ => encode cell) := by
  obtain ⟨T,U⟩ := HonestSuffixCode.fields input Q
  have H := SenderCircuitServe.send A input N K J T U
  apply transform (fun x => relay (valid₀ (n x)) (q x).1 (v x) shape) H
  intro Y s z a y D E
  exact HonestSuffixCode.check hf C W D.fit (D.get N) (D.get T) (D.get V) S E

theorem next {o : X → Report} (input : Fits r u) (N : Computes r u (digits n))
    (K : Computes r u (digits k)) (J : Computes r u (digits j))
    (O : Computes r u (fun x => encode cell (o x))) :
    Serves r u (fun x => after (send₀ (n x) (k x)) (valid₀ (n x)) (j x) (o x))
      (fun _ => 1) (fun _ => encode cell) := by
  apply ResponseSamplerOption.serves (o := o) (e := fun _ => cell) input O
  · intro Y s z a y D h E
    simp only [h]
    exact first hf C W A (q := fun i => (y i).2) D.fit (D.get N) (D.get K)
      (plus D.fit (D.get J) (number D.fit 1)) (HonestSuffixCode.parts (a := y) D.fit E).2
      (literal D.fit []) HonestSuffixCode.unit
  · intro Y s z a D h
    simp only [h,after]
    exact failed D.fit

theorem pair (input : Fits r u) (N : Computes r u (digits n))
    (K : Computes r u (digits k)) (J : Computes r u (digits j))
    (Q : Computes r u (fun x => point (q x))) (V : Computes r u v) :
    Serves r u (fun x => pivot (send₀ (n x) (k x)) (valid₀ (n x)) (j x) (q x) (v x))
      (fun _ => 2) (fun _ => encode cell) := by
  have H := first hf C W A input N K J Q V HonestSuffixCode.empty
  apply thenDo (m := fun _ => 1)
    (fun x => after (send₀ (n x) (k x)) (valid₀ (n x)) (j x)) H K (number input 1)
  intro Y s z a h D _ _ E
  exact next hf C W A D.fit (D.get N) (D.get K) (D.get J) E

theorem bit (input : Fits r u) (N : Computes r u (digits n))
    (K : Computes r u (digits k)) (O : Computes r u (digits offset))
    (P : Computes r u (digits pos)) (Q : Computes r u (fun x => point (q x)))
    (V : Computes r u v) :
    Serves r u (fun x => HonestSuffixBit.bit (send₀ (n x) (k x)) (valid₀ (n x)) (offset x)
      (pos x) (q x) (v x)) (fun _ => 2) (fun _ => encode entry) := by
  have J := plus input O (WordAlgorithmMul.times input (number input 2) P)
  apply transform (fun _ => HonestSuffixBit.answer) (pair hf C W A input N K J Q V)
  intro Y s z a y D E
  exact HonestSuffixCode.answer (o := y) D.fit E

end
end OwfCommit.HonestSuffixPivot
