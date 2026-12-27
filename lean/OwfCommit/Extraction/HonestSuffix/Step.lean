import OwfCommit.Extraction.HonestSuffix.Pivot
import OwfCommit.Extraction.HonestSuffix.Basic

/-! Generate one scheduled row and its two adaptive sends. Row length
is determined by the remaining number of pivots. -/
namespace OwfCommit.HonestSuffixStep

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

open HonestSuffixLoop (State act emit tick)
open HonestSuffix (stage)
open ResponseSamplerLocal (map)
open WordAlgorithmBit (uniformBits)
open WordAlgorithmSub (minus)
open InteractiveHashing (encodeRow)

section
variable {X : Type} {r c : X → ℕ} {u prior : X → Word}
    {o : X → Option (Bool × HonestSuffixCode.Point)}

theorem extend (x : ∀ i, Bits (c i)) (input : Fits r u)
    (S : Computes r u prior) (R : Computes r u (fun i => List.ofFn (x i)))
    (E : Computes r u (fun i => encode HonestSuffixCode.entry (o i))) :
    Computes r u (fun i => encode HonestSuffixCode.cell (emit (prior i) (x i) (o i))) := by
  apply byCode (o := o) (e := fun _ => HonestSuffixCode.entry) input E
  · intro Y a y h A
    have D := input.restrict a
    obtain ⟨B,Q⟩ := HonestSuffixCode.entryParts (b := y) D A
    have T := cat D (S.restrict a) (cat D (R.restrict a) B)
    exact (cat D (literal D [true]) (cat D (wrap D T) Q)).output (fun i => by rw [h i]; rfl)
  · intro Y a h
    exact (literal (input.restrict a) [false]).output (fun i => by rw [h i]; rfl)

end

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

theorem fresh {c : X → ℕ} (input : Fits r u) (N : Computes r u (digits n))
    (K : Computes r u (digits k)) (O : Computes r u (digits offset)) (L : Computes r u (digits c))
    (P : Computes r u (digits pos)) (Q : Computes r u (fun x => point (q x)))
    (S : Computes r u v) :
    Serves r u (fun x => act (stage A (n x) (k x) (valid₀ (n x)) (offset x))
      (c x) (pos x) (some (v x,q x))) (fun _ => 3) (fun _ => encode cell) := by
  have D := HonestSuffixCoins.serves input (SenderCircuitUniform.sizes A input N).1 K L
  apply thenDo (m := fun _ => 2) (fun x (y : Bits (c x)) =>
    map (stage A (n x) (k x) (valid₀ (n x)) (offset x) (pos x) (q x) (encodeRow (pos x) y))
      (emit (v x) y)) D K (number input 1)
  intro Y s z a h H _ _ R
  let b := fun i => (HonestSuffixCoins.draw (SenderMachine.width A (n (a i))) (k (a i))
    (c (a i))).output (h i)
  have row : Computes s z (fun i => encodeRow (pos (a i)) (b i)) :=
    cat H.fit (uniformBits H.fit (H.get P) false) (cat H.fit (literal H.fit [true]) R)
  have U := HonestSuffixPivot.bit hf C W A (q := fun i => q (a i))
    H.fit (H.get N) (H.get K) (H.get O) (H.get P) (H.get Q) row
  apply transform (fun i => emit (v (a i)) (b i)) U
  intro Z t l g y G E
  exact extend (o := y) (fun i => b (g i)) G.fit ((H.trans G).get S) (G.get R) E

theorem one {o : X → State Point}
    (input : Fits r u) (N : Computes r u (digits n)) (K : Computes r u (digits k))
    (O : Computes r u (digits offset)) (M : Computes r u (digits m))
    (L : Computes r u (digits w)) (P : Computes r u (digits pos))
    (J : Computes r u (digits j)) (S : Computes r u (fun x => encode cell (o x))) :
    Serves r u (fun x => tick (stage A (n x) (k x) (valid₀ (n x)) (offset x))
      (m x) (w x) (pos x) (j x) (o x)) (fun _ => 3) (fun _ => encode cell) := by
  have B := plus input L (minus input M (plus input J (number input 1)))
  have T := plus input P J
  apply ResponseSamplerOption.serves (o := o) (e := fun _ => cell) input S
  · intro Y s z a y H h D
    obtain ⟨V,Q⟩ := HonestSuffixCode.parts (a := y) H.fit D
    simp only [h]
    exact fresh hf C W A (q := fun i => (y i).2) H.fit (H.get N) (H.get K)
      (H.get O) (H.get B) (H.get T) Q V
  · intro Y s z a H h
    simp only [h,tick,act]
    exact failed H.fit

end
end OwfCommit.HonestSuffixStep
