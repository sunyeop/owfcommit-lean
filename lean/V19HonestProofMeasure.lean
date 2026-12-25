import V19HonestProofCompute

/-! Compute receiver row sizes, the clock of either phase and public repetition counts. -/
namespace OwfCommit.V19HonestProofMeasure

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FairTapeMachine (WidthCode WidthProgram)
open V19CircuitProofTable (room lift index source extended)
open V19RoutineProofSum (logTwo numEq testLt modulo)
open V19Parameters V19HonestProofLevels V19HonestProofSeeds
open V19HonestProofMaximum (usage maxSender)
open V19HonestProofCalendar (rowBits exchange coins charge line phase)
open V19HonestProofCompute
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def Charge (v : ℕ → ℕ → ℕ) : Prop :=
  ∀ {X : Type} {r a b : X → ℕ} {u : X → Word}, Fits r u → Computes r u (digits a) →
    Computes r u (digits b) → Computes r u (digits fun x => v (a x) (b x))

theorem exchanges : Charge exchange := by
  intro X r a b u input A B
  exact times input (number input 2) (minus input (times input (number input 7) A) B)

theorem receiver : Charge coins := by
  intro X r a b u input A B
  have h := minus input (times input (number input 7) A) B
  have t := times input h (plus input (times input (number input 2) B) h)
  exact V19RoutineProofSum.floor input (minus input t h) (number input 2)

variable {X : Type} {r n j d a : X → ℕ} {u : X → Word} {v : ℕ → ℕ → ℕ}

theorem atLevel (input : Fits r u) (N : Computes r u (digits n)) (D : Computes r u (digits d))
    (J : Computes r u (digits j)) (V : Charge v) :
    Computes r u (digits fun x => line v (n x) (d x) (j x)) := by
  have o := number input 1
  have lhs := maximum input N D
  have rhs := times input (number input 7) (out input N (minus input J o))
  apply numEq (V input (testLt input J o lhs rhs) (out input N J))
  intro x
  simp [line,inputWidth]

theorem measure (input : Fits r u) (N : Computes r u (digits n)) (D : Computes r u (digits d))
    (A : Computes r u (digits a)) (V : Charge v) :
    Computes r u (digits fun x => phase v (n x) (d x) (a x)) := by
  have H := logTwo input N
  have L := plus input H (number input 1)
  have nodes := perLevel input H (bound7 input N) (fun x => line v (n x) (d x))
    (atLevel (room input L) (lift input L N) (lift input L D) (V19CircuitProofTable.index input L) V)
  exact plus input (times input A nodes) (V input (times input A (calcK input N)) A)

theorem normal (input : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun x => if output (n x) 0 < n x then 1 else 0) :=
  testLt input (out input N (number input 0)) N (number input 1) (number input 0)

theorem grid (input : Fits r u) (N : Computes r u (digits n)) (A : Computes r u (digits a)) :
    Computes r u (digits fun x => V19Grid.gridCount (n x) (a x)) :=
  times input (times input N (septenary input (logTwo input N) (bound7 input N)))
    (plus input A (number input 2))

theorem repeats (input : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun x => SequentialSoundness.logSquaredRounds (n x)) :=
  maximum input (number input 1) (power input (logTwo input N) 2)

end OwfCommit.V19HonestProofMeasure
