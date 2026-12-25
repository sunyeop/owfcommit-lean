import V19GuessProofBranch
import V19GuessProofSize
import V19GuessProofEmit

/-! A single budget covering every reachable terminal frame and its uniform verified-body code. -/
namespace OwfCommit.V19GuessProofBank

open ClassicalInteraction Matrix CompilerTarget TwoPhaseCommitment
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofSlice
open V19RoutineProofBit V19RoutineProofSub
open V19RoutineProofHistory (History)
open V19HonestProofCases (Bit)
open V19FairTapeMachine (WidthCode)
open V19PublicKey V19IndexedWireHash
open V19UniformSender (Program width)
open V19FiniteGateSet (basis)
open scoped Classical
noncomputable section
set_option maxHeartbeats 220000
set_option maxRecDepth 2200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule
open V19ResponderProofOption (encode)
open V19ResponderProofData (Serves Access Slots)
open V19ResponderProofCompose (fixed transform)
open V19RoutineProofScan (project wrap)
open V19RoutineProofTrace (record)
open V19UniformSender (interpreter memory)
open V19GuessProofPrefix (Place step span)
open V19SendProofPlan (send)
open private OwfCommit.V19NativeTrial.destination from V19NativeTrial
open V19CircuitProofPacket (cat)
open V19GuessProofFrame (place placeData format parse unpack report reportData sent)
open V19RoutineProofRelease
open V19FlowProofPlan (Plan)
open V19ResponderProofLocal (bind constant)
open V19ResponderProofCompose (thenDo)
open V19EndProofScript (Row Static first)
open V19FlowProofLocal (action)
open V19GuessProofBody (Body Built)
open V19GuessProofBranch (bool unit follow verify detect phase either route)
open V19GuessProofBody (test run)
open V19GuessProofRead (result)
open V19GuessProofTerminal (terminal)
open V19SendProofPlan (prepare read)
open V19GuessProofSize (sizeOfPlace)
open V19GuessProofBody (cost Clean)
open V19GuessProofTerminal (Good)
open V19RoutineProofGrowth
open V19StackProofCompose

variable {X : Type} {r n k l : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

structure Entry (l : X → ℕ) where
  index : X
  trace : Transcript
  ctrl : Message
  short : sizeOfPlace (some (trace,ctrl)) ≤ l index + 4

def frame (u : X → Word) (y : Entry l) : Word :=
  GraphWire.frame (u y.index) ++ placeData (y.trace,y.ctrl)

def scale (r : X → ℕ) (y : Entry l) := r y.index

theorem fitCode (input : Fits r u) (L : Poly r l) : Fits (scale (l := l) r) (frame u) := by
  let a := fun y : Entry l => y.index
  have P : Poly (scale r) (fun y : Entry l => (u y.index).length) := input.restrict a
  have B : Poly (scale r) (fun y : Entry l => l y.index) := L.restrict a
  apply Poly.mono ((((const _ 2).mul P).add (const _ 1)).add (B.add (const _ 4)))
  intro y
  have H := y.short
  simp only [sizeOfPlace,place,encode,List.length_cons] at H
  simp only [frame,List.length_append,GraphWire.frame_length]
  omega

theorem getCode (input : Fits r u) (L : Poly r l) :
    Access r u (scale r) (frame (l := l) u) Entry.index ∧
    History (scale r) (frame (l := l) u) Entry.trace ∧
    Computes (scale r) (frame (l := l) u) Entry.ctrl := by
  have fit := fitCode input L
  have U := project (v := fun y : Entry l => u y.index)
    (w := fun y => placeData (y.trace,y.ctrl)) fit (identity _ _)
  exact ⟨⟨fit,self _,U.1⟩, parse (p := fun y => (y.trace,y.ctrl)) fit U.2⟩

local notation "S₀" => V19Grid.schedule I.wire f
local notation "R₀" => V19Abort.rule I.wire f

abbrev Outputs (A : Program) (n : X → ℕ) :=
  ∀ x, Transcript → Message → Body (width A (n x))

variable (A : Program) {b : ∀ x, Fin ((V19Grid.schedule I.wire f).componentsPred (n x)+1)}

structure Bank (I : Index F) (f : FunctionFamily d) (A : Program) (n : X → ℕ)
    (b : ∀ x, Fin ((V19Grid.schedule I.wire f).componentsPred (n x)+1))
    (r : X → ℕ) (u : X → Word) (l k : X → ℕ) (D : Outputs A n) : Prop where
  width : Computes r u (digits k)
  room : ∀ x, A.gates.fuel (n x) ≤ k x
  good : ∀ x t c, sizeOfPlace (some (t,c)) ≤ l x →
    Clean (D x t c) ∧ cost (D x t c) ≤ k x ∧
      Good (V19Grid.schedule I.wire f) (V19Abort.rule I.wire f) A (n x) (b x) t c (D x t c)
  codes : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (a : Y → X)
    (t : Y → Transcript) (c : Y → Message), Access r u s v a →
    History s v t → Computes s v c →
    (∀ y, sizeOfPlace (some (t y,c y)) ≤ l (a y)) →
    Built s v (fun y => D (a y) (t y) (c y))

theorem build (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (input : Fits r u)
    (R : Computes r u (digits r)) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (b x).val)) (L : Poly r l) :
    ∃ k D, Bank I f A n b r u l k D := by
  obtain ⟨H,T,U⟩ := getCode input L
  let j := fun y : Entry l => b y.index
  obtain ⟨E,B,G⟩ := V19GuessProofEmit.build hf C W A (b := j) H.fit (H.get R)
    (H.get N) (H.get J) T U
  obtain ⟨coeff,degree,le⟩ := size H.fit (V19GuessProofBody.cost_code H.fit B)
  let cap := fun x => coeff * (r x+1)^degree
  let k := fun x => A.gates.fuel (n x) + cap x
  let fallback : X → Entry l := fun x =>
    ⟨x,[],[],show 4 ≤ l x + 4 from Nat.le_add_left _ _⟩
  let D : Outputs A n := fun x t c =>
    if small : sizeOfPlace (some (t,c)) ≤ l x then
      E ⟨x,t,c,small.trans (Nat.le_add_right _ _)⟩
    else E (fallback x)
  refine ⟨k,D,?_,fun x => Nat.le_add_right _ _,?_,?_⟩
  · exact plus input (V19SendProofUniform.sizes A input N).2.1
      (V19RoutineProofMul.fuel input R coeff degree)
  · intro x t c h
    let y : Entry l := ⟨x,t,c,h.trans (Nat.le_add_right _ _)⟩
    simp only [D,dite_eq_left h]
    exact ⟨B.clean y,(le y).trans (Nat.le_add_left (cap x) _),G y⟩
  · intro Y s v a t c P F M L
    let q : Y → Entry l := fun y => ⟨a y,t y,c y,(L y).trans (Nat.le_add_right _ _)⟩
    have access : Access (scale r) (frame u) s v q :=
      ⟨P.fit,P.scale,cat P.fit (wrap P.fit P.read) (format P.fit F M)⟩
    have eq : (fun y => D (a y) (t y) (c y)) = fun y => E (q y) := by
      funext y
      simp only [D,dite_eq_left (L y)]
      rfl
    rw [eq]
    exact V19GuessProofBranch.built_pull B access

end
end OwfCommit.V19GuessProofBank
