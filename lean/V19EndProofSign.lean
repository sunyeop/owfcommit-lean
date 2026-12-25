import V19ProbeProofLoad
import V19ReadoutProofBlock
import V19BootProofWord

/-! Compile one diagonal bit oracle with the classical data and scale
carried by literals preceding the original quantum register. -/
namespace OwfCommit.V19EndProofSign
open V19StackProofCode V19StackProofUnary V19RoutineProofCalc V19RoutineProofGrowth
open V19RoutineProofJoin V19RoutineProofLoop V19RoutineProofSub
open V19StackProofCompose V19RoutineProofFlush V19RoutineProofRelease V19RoutineProofMul
open V19RoutineProofChoose V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable (Given)
open V19RoutineProofSequence (Data)
open V19CircuitProofTable (room index lift extended)
open V19RoutineProofPredicate (branch natLt)
open V19ProbeProofUniform (SignMachine span)
open V19ProbeProofPhase (q)
open V19ProbeProofLoad
open V19ReadoutProofBlock (header header_eq row_eq)
open V19GateStream (rawStep)
open V19DecodeProofList (Commands)
open V19DecodeProofWalk (Steps)
open V19FiniteGateSet (basis)
open SimulatorCost Matrix
open V19EmitProofMoments (phase)
open V19BootProofWord (position)
noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r p a : X → ℕ} {u : X → Word}

def Uniform (r : X → ℕ) (u : X → Word) (sign : ∀ x, Bits (p x) → Bool) : Prop :=
  ∀ {Y : Type} {s : Y → ℕ} {z : Y → Word} (f : Y → X) (b : ∀ i, Bits (p (f i))),
    Fits s z → Computes s z (digits fun i => r (f i)) → Computes s z (fun i => u (f i)) →
    Computes s z (fun i => List.ofFn (b i)) → Computes s z (fun i => [sign (f i) (b i)])

def addresses {h : ℕ} (head : Bits h) (p : ℕ) : Fin (h+p) → Address p :=
  Fin.append (Sum.inl ∘ head) Sum.inr

theorem join {h p : ℕ} (head : Bits h) (b : Bits p) :
    packet (addresses head p) b = List.ofFn (Fin.append head b) := by
  apply congrArg List.ofFn
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [addresses,V19ProbeProofLoad.read]

def table (r : ℕ) (u : Word) (p : ℕ) := addresses (header r u) p

theorem controller (sign : ∀ x, Bits (p x) → Bool) (uniform : Uniform r u sign) :
    ∃ S : SignMachine, ∀ x b, S.Reads (packet (table (r x) (u x) (p x)) b) (sign x b) := by
  let Y := Σ x, Bits (p x)
  let f := fun i : Y => i.1
  let b := fun i : Y => i.2
  let z := fun i : Y => packet (table (r i.1) (u i.1) (p i.1)) i.2
  have input : Fits (span z) z := self _
  have root : Computes (span z) z
      (V19RoutineProofPair.pair (fun i => r (f i)) (fun i => GraphWire.frame (u (f i)) ++ List.ofFn (b i))) :=
    (identity _ z).output (fun i => (join ..).trans (row_eq ..))
  have budget := fits_of_computes root input
  have R := root.seq (V19RoutineProofPair.head budget)
  have tail := root.seq (V19RoutineProofPair.tail budget)
  obtain ⟨U,A⟩ := V19RoutineProofScan.project (v := fun i => u (f i))
    (w := fun i => List.ofFn (b i)) input tail
  obtain ⟨S,ok⟩ := V19ProbeProofUniform.machine z (fun i => sign (f i) (b i)) (uniform f b input R U A)
  exact ⟨S,fun x y => ok ⟨x,y⟩⟩

theorem given (head : ∀ x, Bits (a x)) (input : Fits r u)
    (A : Computes r u (digits a)) (P : Computes r u (digits p))
    (L : Computes r u (fun x => List.ofFn (head x))) :
    Given r u (fun x => a x + p x) (fun x i => ones (code (addresses (head x) (p x) i))) := by
  let n := fun x => a x + p x
  have N := plus input A P
  have h := room input N
  have I := index input N
  have J := lift input N A
  apply branch h (natLt h I J)
  · let Y := {i : Range n // i.2.val < a i.1}
    let f := fun i : Y => i.val
    let j := fun i : Y => (⟨i.val.2.val,i.property⟩ : Fin (a i.val.1))
    have bit := V19RoutineProofBit.readBit (v := fun i : Y => head i.val.1) (i := j)
      (Poly.restrict h f) ((V19RoutineProofPair.tail h).restrict f |>.seq
        (L.restrict fun i : Y => i.val.1)) (I.restrict f)
    apply (V19RoutineProofBit.toCount bit).output
    intro i
    have eq : i.val.2 = Fin.castAdd (p i.val.1) (j i) := Fin.ext rfl
    simp only [digits,addresses,eq,Fin.append_left,Function.comp_apply]
    cases head i.val.1 (j i) <;> rfl
  · let Y := {i : Range n // ¬ i.2.val < a i.1}
    let f := fun i : Y => i.val
    apply ((plus h (minus h I J) (number h 2)).restrict f).output
    intro i
    let j : Fin (p i.val.1) := ⟨i.val.2.val-a i.val.1,by
      have := i.property
      have top : i.val.2.val < a i.val.1+p i.val.1 := i.val.2.isLt
      omega⟩
    have eq : i.val.2 = Fin.natAdd (a i.val.1) j :=
      Fin.ext (by simp only [j,Fin.val_natAdd]; have := i.property; omega)
    change ones (j.val+2) = _
    simp only [addresses,eq,Fin.append_right,code]

def law {p t : ℕ} (g : Steps (p+t)) (sign : Bits p → Bool) : Prop :=
  ∀ x i, run g i (basis _ (blank x t)) =
    if i = basis _ (blank x t) then (phase (sign x) : ℂ) else 0

theorem compile (input : Fits r u) (R : Computes r u (digits r))
    (P : Computes r u (digits p)) (sign : ∀ x, Bits (p x) → Bool)
    (uniform : Uniform r u sign) :
    ∃ t : X → ℕ, ∃ g : ∀ x, Steps (p x+t x),
      Computes r u (digits t) ∧ Commands r u (fun x => (g x).map rawStep) ∧
      ∀ x, law (g x) (sign x) := by
  obtain ⟨S,ok⟩ := controller sign uniform
  let H := fun x => header (r x) (u x)
  have bytes : Computes r u (fun x => List.ofFn (H x)) :=
    (V19RoutineProofPair.mk input R (V19RoutineProofScan.wrap input (identity _ u))).output
      (fun _ => (header_eq _ _).symm)
  have A := V19HonestProofBits.width input bytes
  have F := V19ProbeProofLoad.uniform S (address := fun x => table (r x) (u x) (p x))
    input P (plus input A P) (given H input A P bytes)
  exact ⟨_,fun x => stage S (table (r x) (u x) (p x)),
    (V19ProbeProofEmit.full S.machine input (plus input A P)).qubits,
    F.forward,fun x b => entry S _ b (ok x b)⟩

end
end OwfCommit.V19EndProofSign
