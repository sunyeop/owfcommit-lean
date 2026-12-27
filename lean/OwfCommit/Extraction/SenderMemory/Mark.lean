import OwfCommit.Extraction.SenderMemory.Sign
import OwfCommit.Extraction.SenderMemory.Cast
import OwfCommit.Circuits.RowSynthesis.Walsh

/-! Detect a uniformly computable property of the retained basis index
by writing one bit into a fresh environment and returning all scratch
wires to zero. The two measured blocks are the complementary selectors. -/
namespace OwfCommit.SenderMemoryMark
open SenderMemorySign
open StackProgramCode StackProgramUnary WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin WordAlgorithmRelease
open GateStream (rawStep)
open VerifierInputList (Commands)
open VerifierInputWalk (Steps)
open FiniteGateSet SimulatorCost Matrix
open RowSynthesisMoments (phase)
open RowSynthesisWalsh (ket single)
open PhaseProbeLoad (blank)
open EdgeDephasing (selectionProjector)
open MeasuredProgramLocal (block)
open SenderMemoryCast (asWord)
open private OwfCommit.FiniteGateSet.scale_square from OwfCommit.Circuits.Gates.FiniteGateSet
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {p t : ℕ} {sign : Bits p → Bool}

def probe (sign : Bits p → Bool) (y : Bits (p+1)) : Bool :=
  y (Fin.last p) && sign (y ∘ Fin.castAdd 1)

def bit (x : Bits p) (b : Bool) : Bits (p+1) := Fin.append x (fun _ => b)

def full (x : Bits p) (b : Bool) (t : ℕ) := blank (bit x b) t
def port (p t : ℕ) := Fin.castAdd t (Fin.last p)
def gate (p t : ℕ) : Steps (p+1+t) := [stepOf (.h (port p t))]

theorem phase_probe (x : Bits p) (b : Bool) : probe sign (bit x b) = (b && sign x) := by
  have last : Fin.last p = Fin.natAdd p (0 : Fin 1) := Fin.ext (by simp)
  simp [probe,bit,last,Function.comp_def]

theorem flip (x : Bits p) (b c : Bool) :
    Function.update (full x b t) (port p t) c = full x c t := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k : Fin 1 => ?_) j
    · have ne : Fin.castAdd t (Fin.castAdd 1 k) ≠ port p t :=
        fun e => by have := congrArg Fin.val e; simp [port] at this; omega
      simp [Function.update_of_ne ne,full,blank,bit]
    · have same : Fin.natAdd p k = Fin.last p := by
        fin_cases k
        exact Fin.ext (by simp)
      rw [show Fin.castAdd t (Fin.natAdd p k) = port p t from congrArg (Fin.castAdd t) same,
        Function.update_self]
      unfold port
      rw [← same]
      simp [full,blank,bit]
  · have ne : Fin.natAdd (p+1) j ≠ port p t :=
      fun e => by have := congrArg Fin.val e; simp [port] at this; omega
    simp [Function.update_of_ne ne,full,blank]

theorem hadamard (x : Bits p) (b : Bool) :
    run (gate p t) * ket (full x b t) =
      ∑ c : Bool, hMatrix c b • ket (full x c t) := by
  have here : full x b t (port p t) = b := by
    have last : Fin.last p = Fin.natAdd p (0 : Fin 1) := Fin.ext (by simp)
    simp [full,blank,port,last,bit]
  simp only [gate,single,here,flip]

def mark (g : Steps (p+1+t)) := gate p t ++ g ++ gate p t

theorem action (g : Steps (p+1+t)) (h : law g (probe sign)) (x : Bits p) :
    run (mark g) * ket (full x false t) = ket (full x (sign x) t) := by
  have act (c : Bool) :
      run g * ket (full x c t) = (phase (c && sign x) : ℂ) • ket (full x c t) := by
    ext i j : 1
    simp only [Matrix.mul_apply,ket,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,Matrix.smul_apply,smul_eq_mul]
    exact (h (bit x c) i).trans (by rw [phase_probe]; rfl)
  rw [mark,run_append,run_append,Matrix.mul_assoc,Matrix.mul_assoc,hadamard]
  simp only [Matrix.mul_sum,Matrix.mul_smul,act,hadamard]
  simp only [Fintype.sum_bool,smul_add,smul_smul]
  ext i j : 1
  cases sign x <;> simp [Matrix.smul_apply,hMatrix,phase,smul_eq_mul,OwfCommit.FiniteGateSet.scale_square] <;> ring

def tag (t : ℕ) (b : Bool) : Bits (1+t) :=
  Fin.append (fun _ : Fin 1 => b) (fun _ => false)

def labels (t : ℕ) : Bool ↪ Bits (1+t) where
  toFun := tag t
  inj' := by
    intro b c eq
    simpa [tag] using congrFun eq (Fin.castAdd t (0 : Fin 1))

theorem full_list (x : Bits p) (b : Bool) (t : ℕ) :
    List.ofFn (full x b t) = List.ofFn x ++ List.ofFn (tag t b) :=
  SenderMemoryCast.append x (fun _ : Fin 1 => b) (fun _ : Fin t => false)

def measure (g : Steps (p+1+t)) := asWord p (1+t) (Nat.add_assoc ..) (mark g)

theorem measured (g : Steps (p+1+t)) (h : law g (probe sign)) (x y : Bits p) (a : Bits (1+t)) :
    block (measure g) a (basis _ y) (basis _ x) =
      if y = x ∧ a = tag t (sign x) then 1 else 0 := by
  have input : List.ofFn (full x false t) = List.ofFn x ++ List.replicate (1+t) false := by
    rw [full_list]
    simp [tag,List.ofFn_fin_append,List.ofFn_const,List.replicate_add]
  let yy := CoherentSimulationShape.bits (p+1+t) (List.ofFn y ++ List.ofFn a)
  have output : List.ofFn yy = List.ofFn y ++ List.ofFn a :=
    CoherentSimulationShape.of_bits (by simp [Nat.add_assoc])
  refine (SenderMemoryCast.read (Nat.add_assoc p 1 t) (mark g) x y a
    (full x false t) yy input output).trans ?_
  have val := congrArg (fun A : Matrix _ Unit ℂ => A (basis _ yy) ()) (action g h x)
  simp only [Matrix.mul_apply,ket,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,(basis _).injective.eq_iff] at val
  rw [val]
  apply if_congr _ rfl rfl
  constructor
  · intro eq
    have same : Fin.append y a = Fin.append x (tag t (sign x)) := by
      apply List.ofFn_injective
      rw [List.ofFn_fin_append,List.ofFn_fin_append,← output,eq,full_list]
    exact ⟨funext fun i => by simpa using congrFun same (Fin.castAdd (1+t) i),
      funext fun i => by simpa using congrFun same (Fin.natAdd p i)⟩
  · rintro ⟨rfl,rfl⟩
    exact List.ofFn_injective (output.trans (full_list ..).symm)


variable {X : Type} {r P : X → ℕ} {u : X → Word}

theorem uniform {sign : ∀ x, Bits (P x) → Bool}
    (H : Uniform r u sign) :
    Uniform r u (p := fun x => P x+1) (fun x => probe (sign x)) := by
  intro Y s z f y input R U B
  have N : Computes s z (digits fun i => P (f i)) :=
    (WordAlgorithmSub.minus input (HonestImplementationBits.width input B) (number input 1)).output
      (fun i => by simp [digits])
  have bit := WordAlgorithmBit.readBit (v := y) (i := fun i => Fin.last (P (f i))) input B N
  have left : Computes s z (fun i => List.ofFn (y i ∘ Fin.castAdd 1)) := by
    apply (WordAlgorithmSlice.take input B N).output
    intro i
    apply List.ext_getElem
    · simp
    · intro j a b
      rw [List.getElem_take,List.getElem_ofFn,List.getElem_ofFn]
      rfl
  have val := H f (fun i => y i ∘ Fin.castAdd 1) input R U left
  apply (WordAlgorithmBit.byBit input bit val (literal input [false])).output
  intro i
  dsimp only [probe]
  cases (y i) (Fin.last _) <;> rfl

theorem command {T : X → ℕ} (g : ∀ x, Steps (P x+1+T x)) (input : Fits r u)
    (width : Computes r u (digits P)) (C : Commands r u (fun x => (g x).map rawStep)) :
    Commands r u (fun x => VerifierInputLoad.instructions (measure (g x))) := by
  have G : Commands r u (fun x => (gate (P x) (T x)).map rawStep) :=
    GateStreamCodeCommands.one input (GateStreamCodeCommands.h input (literal input [false]) width)
  simp only [measure,SenderMemoryCast.asWord_raw,mark,List.map_append]
  exact WordAlgorithmList.concatenate input (WordAlgorithmList.concatenate input G C) G

end
end OwfCommit.SenderMemoryMark
