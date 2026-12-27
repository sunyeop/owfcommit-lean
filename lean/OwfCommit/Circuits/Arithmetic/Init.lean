import OwfCommit.Circuits.Arithmetic.Layout
import OwfCommit.Machines.ReversibleTransducerIO

/-! A finite emitter for the validity and data input registers of a framed computation. -/
namespace OwfCommit.GateArithmeticInit

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open FiniteGateSet RewindCompilerBits
open GateStream (unary)
open GateArithmeticPacket
open UniformWordMachine GateArithmeticLogic
open ReversibleTransducerStep (Label Stack Bank Wire width coord pc cell outputBank clockBank)
open ReversibleTransducerLogic (Test)
open GateArithmeticCoord GateArithmeticTable
open GateArithmeticLayout
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.ReversibleTransducerIO.initializeWire from OwfCommit.Machines.ReversibleTransducerIO

open ReversibleTransducerIO (inputWire initialize_coord)

theorem addr (m : ℕ) (i : Fin m) (data : Bool) :
    (inputWire m i data).val = if data then m+i.val else i.val := by
  cases data <;> rfl

variable {X : Type} {r m n t s d : X → ℕ} {u : X → Word}

theorem firstPc (input : Fits r u) (P : Program) (m n s : X → ℕ)
    (T : Computes r u (digits t)) (q : Option (Label P)) :
    Renders r u (fun x => column 0 (t x) (s x)
      (OwfCommit.ReversibleTransducerIO.initializeWire P (m x) (n x) (pc q))) := by
  by_cases h : q = some 0
  · simp only [OwfCommit.ReversibleTransducerIO.initializeWire,ite_eq_left h,column,List.flatMap_singleton]
    exact GateArithmeticClause.none input T s
  · simp only [OwfCommit.ReversibleTransducerIO.initializeWire,ite_eq_right h,column,List.flatMap_nil]
    exact fixed input []

theorem firstCell (input : Fits r u) (P : Program) (n s : X → ℕ) (M : Computes r u (digits m))
    (T : Computes r u (digits t)) (k : Bank P) (i : ∀ x, Fin (n x+1))
    (I : Computes r u (digits fun x => (i x).val)) (b : Bool) :
    Renders r u (fun x => column 0 (t x) (s x)
      (OwfCommit.ReversibleTransducerIO.initializeWire P (m x) (n x) (cell k (i x) b))) := by
  cases k with
  | inr => exact fixed input []
  | inl k =>
    by_cases h : k = 0
    · have a : Computes r u (digits fun x => if b then m x+(i x).val else (i x).val) := by
        cases b
        · exact I
        · exact plus input M I
      apply (before input I M (GateArithmeticClause.one input T s (plus input (number input 0) a))
        (fixed input [])).output
      intro x
      by_cases lt : (i x).val < m x
      · simp only [OwfCommit.ReversibleTransducerIO.initializeWire,h,ite_true,lt,dite_true,column,List.flatMap_singleton]
        change _ = clause _ _ [(0+(inputWire (m x) ⟨(i x).val,lt⟩ b).val,true)]
        rw [addr]
      · simp only [OwfCommit.ReversibleTransducerIO.initializeWire,h,ite_true,lt,dite_false,ite_false,column,List.flatMap_nil]
    · simp only [OwfCommit.ReversibleTransducerIO.initializeWire,ite_eq_right h,column,List.flatMap_nil]
      exact fixed input []

theorem initial (input : Fits r u) (P : Program) (M : Computes r u (digits m))
    (N : Computes r u (digits n)) (D : Computes r u (digits d)) (s : X → ℕ) :
    Renders r u (fun x => layer 0 (d x) (s x)
      (ReversibleTransducerIO.«initialize» P (m x) (n x))) := by
  apply emit input N P (fun x j => column 0 (d x+j.val) (s x)
      (ReversibleTransducerIO.«initialize» P (m x) (n x) j))
  · intro q
    simp only [initialize_coord,pc_index]
    exact firstPc input P m n s (plus input D (number input (pcIndex P q))) q
  · intro k b
    simp only [initialize_coord,cell_index]
    have L := plus input N (number input 1)
    have h := room input L
    have pos := GateArithmeticTable.index input L
    have j := location h (lift input L N) P k pos b
    exact firstCell h P (fun i => n i.1) (fun i => s i.1) (lift input L M)
      (plus h (lift input L D) j) k (fun i => i.2) pos b

end OwfCommit.GateArithmeticInit
