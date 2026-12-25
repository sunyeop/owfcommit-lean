import V19BranchProofNative

/-! The input assumption on an emitted row comprises the six pivot
fields and the public approximation and workspace parameters. It is
stable under composition with a readable request. -/
namespace OwfCommit.V19BranchProofWindow

open ClassicalInteraction
open V19FlowProofPlan (Plan Bounded)
open V19CampaignProofBranch (Body)
open V19CampaignProofNode (Row History)
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin
open V19RoutineProofGrowth (Poly const)
open V19RoutineProofMul (times)
open V19RoutineProofSub (minus)
open V19ResponderProofData (Access Serves)
open V19ResponderProofOption (encode)
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19UniformSender (Program width memory observer)
open V19TailProofCode (Point point payload)
open V19BranchProofData (Rows Reached)
open V19EmitProofCoin (Coin)
open V19EmitProofNative (Inputs Accuracy)
open V19PivotProofView (Fields)
open V19EmitProofPlan (plan bill)
open V19TailProofCoins (draw)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] V19Grid.schedule

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (P : BitProtocol) (A : Program)

open V19BranchProofNative (fields body charge query ticks)
open V19EmitProofCodec (output)
open V19RoutineProofSum (logTwo)

def Generates : Prop :=
  ∀ {X : Type} {r : X → ℕ} {u : X → Word} {z : X → Fields} {c : X → Coin}
      {b k : X → ℕ} {use : X → Bool} {y : ∀ x, Bits ((z x).w+1)},
    Inputs r u z → Accuracy r u c b →
    Computes r u (fun x => [use x]) → Computes r u (fun x => List.ofFn (y x)) →
    Computes r u (digits k) →
    Serves r u (fun x => plan hf C W P A (z x) (c x) (b x) (use x) (y x) (k x))
      (fun _ => 1) (fun _ => output)

variable (emit : Generates hf C W P A)
    {X : Type} {r n k off m w b : X → ℕ} {u : X → Word} {coin : X → Coin}
    (cut : ∀ x, Fin (m x+1))

theorem pull {Y : Type} {s : Y → ℕ} {v : Y → Word} {a : Y → X}
    (R : Accuracy r u coin b) (H : Access r u s v a) :
    Accuracy s v (fun y => coin (a y)) (fun y => b (a y)) :=
  ⟨H.get R.flips,H.get R.total,H.get R.inverse,fun y => R.positive (a y)⟩

include emit in
theorem rows (input : Fits r u) (N : Computes r u (digits n)) (K : Computes r u (digits k))
    (O : Computes r u (digits off)) (M : Computes r u (digits m)) (L : Computes r u (digits w))
    (R : Accuracy r u coin b) :
    Rows r u (fun i => body hf C W P A (n i) (k i) (off i) (coin i) (b i))
      (fun _ => 1) (fun i => (cut i).val) (fun i => w i+(m i-(cut i).val)) (fun _ => 0) := by
  constructor
  · intro Y s v a j c q flag y H _ J D Q F₀ Y₀
    obtain ⟨T,U⟩ := V19TailProofCode.fields (q := q) H.fit Q
    exact emit (z := fun i => fields (n (a i)) (off (a i)) (j i) (c i) (q i))
      (use := flag) (y := y)
      ⟨H.fit,H.get N,H.get O,J,D,T,U⟩ (pull R H) F₀ Y₀ (H.get K)
  · have V := (V19SendProofUniform.sizes A input N).2.2.1
    have Z := plus input (plus input (times input (number input 4) (plus input L M))
      (number input 16)) V
    refine ⟨_,size input Z,?_⟩
    intro i j c reach
    exact V19BranchProofNative.growth hf C W P A (n i) (k i) (off i) (coin i) (b i)
      (w i+m i) j c (V19BranchProofNative.span (Nat.le_of_lt_succ (cut i).isLt) reach)

variable {q : X → Point} {y : ∀ i, Bits (w i+m i)}

theorem clock (input : Fits r u) (M : Computes r u (digits m))
    (V : Computes r u (digits fun i => (cut i).val)) :
    Computes r u (digits fun i => ticks (m i) (cut i).val) :=
  plus input (plus input (number input 1) (times input V (number input 1)))
    (times input (minus input M V) (number input 3))

include emit in
theorem serves (input : Fits r u) (N : Computes r u (digits n)) (K : Computes r u (digits k))
    (O : Computes r u (digits off)) (M : Computes r u (digits m)) (L : Computes r u (digits w))
    (V : Computes r u (digits fun i => (cut i).val)) (R : Accuracy r u coin b)
    (Q : Computes r u (fun i => point (q i))) (Y : Computes r u (fun i => List.ofFn (y i))) :
    Serves r u (fun i => query hf C W P A (n i) (k i) (off i) (coin i) (b i)
      (m i) (w i) (cut i) (q i) (y i)) (fun i => ticks (m i) (cut i).val)
      (fun _ => encode payload) := by
  have period := number input 1
  have coins := V19TailProofCoins.serves input (V19SendProofUniform.sizes A input N).1
    K (logTwo input (plus input V period))
  unfold query
  apply V19BranchProofQuery.serves cut (q := q) (y := y)
    (l := fun i => (m i-(cut i).val)*3) input K period M L V Q Y coins
    (rows hf C W P A emit cut input N K O M L R)
  intro Z s v a z H E
  exact V19TailProofUniform.serves hf C W A (q := z) H.fit (H.get N) (H.get K)
    (H.get O) (H.get (minus input M V)) (H.get L) (H.get V) E

include emit in
theorem extended {left right : X → ℕ}
    (input : Fits r u) (N : Computes r u (digits n)) (K : Computes r u (digits k))
    (O : Computes r u (digits off)) (M : Computes r u (digits m)) (L : Computes r u (digits w))
    (V : Computes r u (digits fun i => (cut i).val)) (R : Accuracy r u coin b)
    (Q : Computes r u (fun i => point (q i))) (Y : Computes r u (fun i => List.ofFn (y i)))
    (J : Computes r u (digits left)) (G : Computes r u (digits right)) :
    Serves r u (fun i => V19FlowProofExtend.extend (left i) (right i)
      (query hf C W P A (n i) (k i) (off i) (coin i) (b i) (m i) (w i) (cut i) (q i) (y i)))
      (fun i => ticks (m i) (cut i).val) (fun _ => encode payload) :=
  V19FlowProofExtend.serves (V19SendProofUniform.sizes A input N).1 J G
    (serves hf C W P A emit cut (q := q) (y := y) input N K O M L V R Q Y)

end
end OwfCommit.V19BranchProofWindow
