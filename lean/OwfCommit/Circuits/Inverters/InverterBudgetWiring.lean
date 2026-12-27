import OwfCommit.Circuits.Inverters.InverterBudgetLayout

/-!
# Emitting all locations of the inverter

The packet includes register sizes, readout positions, and the complete
NAND description. In addition, it serializes every quantum gate in every
sweep with its orientation, fixed input bits on each side of the variable
payload, and the full NAND copy for that location. Neither the image nor
the fair tape is supplied to the generator.
-/

namespace OwfCommit.CircuitInverterBudget

open CircuitInverter (Inverter Sized)
open CircuitGates (Circuit wiring emit active sweep_commands)
open CircuitBoolean (Layout)
open CircuitSimulatorMask (Access)
open CircuitSimulatorDriver (Decoder)
open FiniteGateSet (RawStep)
open GateStream (rawStep encodeStep)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmJoin (digits plus number)
open WordAlgorithmPair (pack pair mk)
open WordAlgorithmSlice (joinWords join)
open WordAlgorithmGather (gather words)
open WordAlgorithmRelease (literal)
open WordAlgorithmBit (uniformBits)
open VerifierInputField (unary)
open VerifierInputList (Commands)
open HonestImplementationBits (len)
open GateArithmeticPacket (cat)
open GateArithmeticTable (room lift index)
open StackProgramCompose (Outputs)
open StackProgramUnary (ones)
open UniformWordMachine (Machine)
open private OwfCommit.CircuitBoolean.pack_equal from OwfCommit.Circuits.GateLists.BooleanLayout
open private OwfCommit.CircuitSelector.Controls.describe from OwfCommit.Circuits.Participants.SelectorDirect

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 2200

def schedule (q : ℕ) := ((wiring q).map emit).map rawStep

def site (n m c q t k : ℕ) (l : Message) (a : RawStep) :=
  GraphWire.frame (joinWords (encodeStep a) (joinWords (front n m c k)
    (joinWords (back n m c q t k a) l)))

def row (n m c q t k : ℕ) (l : Message) :=
  (schedule q).flatMap (site n m c q t k l)

def rows (n m c q t : ℕ) (l : Message) :=
  gather (fun i : Fin t => row n m c q t i.val l)

namespace Board

variable {n m : ℕ} (B : Board n m)

def encode :=
  pack B.coins (pack B.qubits (pack B.sweeps (pack B.read.flag (pack B.read.first
    (joinWords B.nand.encode (rows n m B.coins B.qubits B.sweeps B.nand.encode))))))

theorem encode_injective : Function.Injective (encode (n := n) (m := m)) := by
  rintro ⟨a,q,t,⟨f,g⟩,L⟩ ⟨b,r,u,⟨h,i⟩,K⟩ e
  simp only [encode] at e
  obtain ⟨rfl,e₁⟩ := OwfCommit.CircuitBoolean.pack_equal e
  obtain ⟨rfl,e₂⟩ := OwfCommit.CircuitBoolean.pack_equal e₁
  obtain ⟨rfl,e₃⟩ := OwfCommit.CircuitBoolean.pack_equal e₂
  obtain ⟨rfl,e₄⟩ := OwfCommit.CircuitBoolean.pack_equal e₃
  obtain ⟨rfl,e₅⟩ := OwfCommit.CircuitBoolean.pack_equal e₄
  obtain ⟨w,same⟩ := OwfCommit.CircuitBoolean.pack_equal e₅
  have eq := congrArg (List.take L.encode.length) same
  rw [List.take_left,w,List.take_left] at eq
  cases Layout.encode_injective eq
  rfl

/-- Each sweep contains all valid addresses and both directions, even
when the whole circuit happens to implement the identity. -/
theorem locations (y : Bits m) (z : Bits B.coins) :
    (gather (fun _ : Fin B.sweeps => schedule B.qubits)).length = (B.circuit y z).size := by
  rw [WordAlgorithmGather.measure]
  simp [schedule,circuit,Circuit.size]

end Board

section Build

variable {X : Type} {r n m c q t k : X → ℕ} {u l : X → Message}

theorem schedule_computed (input : Fits r u) (Q : Computes r u (digits q)) :
    Commands r u (fun x => schedule (q x)) := by
  let B := fun x => (⟨1,fun _ _ _ => true⟩ : Circuit (q x))
  have all : Access r u B := by
    intro Y f p v i g b I _ _ _ _
    exact literal I [true]
  have every := sweep_commands input Q all (fun _ => 0) (number input 0)
  exact every.output (fun x => by simp [B,active,schedule])

theorem capacity_computed (input : Fits r u) (N : Computes r u (digits n))
    (M : Computes r u (digits m)) (C : Computes r u (digits c))
    (Q : Computes r u (digits q)) (T : Computes r u (digits t)) :
    Computes r u (digits fun x => capacity (n x) (m x) (c x) (q x) (t x)) := by
  have total := plus input N (plus input (plus input M C) (number input 1))
  have twice := WordAlgorithmMul.times input (number input 2) total
  have three := WordAlgorithmMul.times input (number input 3) Q
  exact plus input (plus input (plus input T twice) three) (number input 6)

theorem site_computed {op : X → RawStep} (input : Fits r u)
    (N : Computes r u (digits n)) (M : Computes r u (digits m)) (C : Computes r u (digits c))
    (Q : Computes r u (digits q)) (T : Computes r u (digits t))
    (K : Computes r u (digits k)) (L : Computes r u l)
    (O : Computes r u (fun x => encodeStep (op x))) :
    Computes r u (fun x => site (n x) (m x) (c x) (q x) (t x) (k x) (l x) (op x)) := by
  have data := plus input M C
  have total := plus input N (plus input data (number input 1))
  have head := cat input (cat input (unary input K) (unary input total)) (unary input N)
  have size := plus input (plus input (len input head) data) (len input O)
  have zeros := uniformBits input
    (WordAlgorithmSub.minus input (capacity_computed input N M C Q T) size) false
  have tail := cat input O (cat input (literal input [true]) zeros)
  exact WordAlgorithmScan.wrap input (join input O (join input head (join input tail L)))

theorem row_computed (input : Fits r u)
    (N : Computes r u (digits n)) (M : Computes r u (digits m)) (C : Computes r u (digits c))
    (Q : Computes r u (digits q)) (T : Computes r u (digits t))
    (K : Computes r u (digits k)) (L : Computes r u l) :
    Computes r u (fun x => row (n x) (m x) (c x) (q x) (t x) (k x) (l x)) := by
  apply WordAlgorithmList.collect
    (g := fun x => site (n x) (m x) (c x) (q x) (t x) (k x) (l x)) input
    (schedule_computed input Q)
  intro Y p v i fit V _ op
  exact site_computed (op := fun y => (schedule (q (p y))).get (i y)) fit
    (V.seq (N.restrict p)) (V.seq (M.restrict p)) (V.seq (C.restrict p))
    (V.seq (Q.restrict p)) (V.seq (T.restrict p)) (V.seq (K.restrict p))
    (V.seq (L.restrict p)) op

theorem rows_computed (input : Fits r u)
    (N : Computes r u (digits n)) (M : Computes r u (digits m)) (C : Computes r u (digits c))
    (Q : Computes r u (digits q)) (T : Computes r u (digits t)) (L : Computes r u l) :
    Computes r u (fun x => rows (n x) (m x) (c x) (q x) (t x) (l x)) := by
  apply words input T (w := fun x i => row (n x) (m x) (c x) (q x) (t x) i.val (l x))
  exact row_computed (room input T) (lift input T N) (lift input T M) (lift input T C)
    (lift input T Q) (lift input T T) (index input T)
    ((WordAlgorithmPair.tail (room input T)).seq
      (L.restrict (fun i : WordAlgorithmLoop.Range t => i.1)))

theorem encode_computed (A : Inverter) (D : Decoder) (input : Fits r u)
    (N : Computes r u (digits n)) (M : Computes r u (digits m)) :
    Computes r u (fun x => (board A D (n x) (m x)).encode) := by
  have C := A.coins_uniform.invoke input N
  have Q := A.qubits_uniform.invoke input N
  have T := A.sweeps_uniform.invoke input N
  have H := capacity_computed input N M C Q T
  have L := OwfCommit.CircuitSelector.Controls.describe D input
    (plus input H (number input 1))
  have body := rows_computed input N M C Q T L
  exact mk input C (mk input Q (mk input T (mk input (number input A.layout.flag)
    (mk input (number input A.layout.first) (join input L body)))))

end Build

def publicSize (n m : ℕ) := n+(m+1)
def publicWord (n m : ℕ) := pack n (ones m)

def Emits (A : Inverter) (D : Decoder) (M : Machine) : Prop :=
  ∀ n m, Outputs M (publicSize n m) (publicWord n m) (board A D n m).encode

theorem generate (A : Inverter) (D : Decoder) : ∃ M, Emits A D M := by
  let u := fun x : ℕ × ℕ => publicWord x.1 x.2
  let r := fun x : ℕ × ℕ => publicSize x.1 x.2
  have input : Fits r u := (self r).mono (fun x => by simp [u,publicWord,ones,r,publicSize])
  have F : Fits r (pair Prod.fst (digits Prod.snd)) := input
  have full := encode_computed A D F (WordAlgorithmPair.head F) (WordAlgorithmPair.tail F)
  obtain ⟨M,R⟩ := WordAlgorithmRelease.machine full (fits_of_computes full F)
  exact ⟨M,fun n m => R (n,m)⟩

end
end OwfCommit.CircuitInverterBudget
