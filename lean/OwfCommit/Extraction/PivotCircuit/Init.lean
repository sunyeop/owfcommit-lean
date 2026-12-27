import OwfCommit.Extraction.PivotCircuit.Wire
import OwfCommit.Simulation.Coherent.Stage
import OwfCommit.Machines.ReversibleTransducerLogic

/-! The initial header, empty slots, live tag and copied public row
use only constant and one-literal reversible instructions. -/
namespace OwfCommit.PivotCircuitInit

open Matrix SimulatorCost FiniteGateSet
open VerifierInputWalk (Steps)
open CoherentSimulationShape (Setup physical workspace bits place traceWord input clock zeroes
  work outputs trace_length of_bits of_zero)
open UniformWordMachine (Machine)
open ReversibleTransducerLogic (Layout Test eval read word entry apply_output apply_other)
open RowOperatorSpec (frame memory blank)
open PivotCircuitTransport (load)
open PivotCircuitWire (widen width total mem aux out seat field pack seat_place)
open ProverResponseLaw (insert)
open scoped Classical
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

variable (p n s w : ℕ)

def pins : Layout (total p n s w) w (n+1) where
  input := ⟨Fin.natAdd (p+width n s),by
    intro i j eq
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))⟩
  output := ⟨out p n s w,by
    intro i j eq
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))⟩
  spare := aux p n s w 0
  input_ne_output := by
    intro i j eq
    have h := congrArg Fin.val eq
    change p + ((n+1)+(2+s)) + i.val = p + j.val at h
    omega
  input_ne_spare := by
    intro i eq
    have h := congrArg Fin.val eq
    change p + ((n+1)+(2+s)) + i.val = p + ((n+1)+0) at h
    omega
  output_ne_spare := by
    intro i eq
    have h := congrArg Fin.val eq
    change p + i.val = p + ((n+1)+0) at h
    omega

def constant (w : ℕ) (b : Bool) : List (Test w) := if b then [⟨[],by simp⟩] else []
def copy {w : ℕ} (i : Fin w) : List (Test w) := [⟨[(i,true)],by simp⟩]

@[simp] theorem constant_eval {w : ℕ} (h : Bits w) (b : Bool) :
    eval (constant w b) h = b := by
  cases b <;> simp [constant,eval,Test.eval]

@[simp] theorem copy_eval {w : ℕ} (h : Bits w) (i : Fin w) :
    eval (copy i) h = h i := by simp [copy,eval,Test.eval]

variable (B : Setup) (M : Machine)

def initTrace (h : Bits B.c) := traceWord B M false h 0 [] (CoherentSimulationPad.zeros _)

def expressions : List (List (Test B.c)) :=
  (false :: (B.header ++ clock B 0)).map (constant B.c) ++
    List.ofFn (@copy B.c) ++
      (zeroes (B.t * B.k) ++ zeroes (work B M) ++ zeroes (outputs B) ++
        [false,false,true]).map (constant B.c)

theorem expressions_eval (h : Bits B.c) :
    (expressions B M).map (fun f => eval f h) = initTrace B M h ++ [true] := by
  simp [expressions,initTrace,traceWord,input,RoundSchedulePlan.bytes,of_zero,
    List.map_ofFn,Function.comp_def]

def programs : Fin (workspace B M + 1) → List (Test B.c) :=
  fun i => ((expressions B M)[i.val]?).getD []

theorem programs_eval (h : Bits B.c) :
    (fun i => eval (programs B M i) h) =
      Fin.append (bits (workspace B M) (initTrace B M h)) (fun _ : Fin 1 => true) := by
  apply List.ofFn_injective
  have sz : (initTrace B M h).length = workspace B M :=
    trace_length B M false (Nat.zero_le _) h (Nat.zero_le _) _
  rw [List.ofFn_fin_append,of_bits sz]
  have last : List.ofFn (fun _ : Fin 1 => true) = [true] := by simp
  rw [last,← expressions_eval]
  have len : ((expressions B M).map (fun f => eval f h)).length = workspace B M + 1 := by
    rw [expressions_eval,List.length_append,sz]
    rfl
  apply List.ext_getElem
  · simp only [List.length_ofFn,len]
  · intro i _ hi
    have hi' : i < (expressions B M).length := by simpa using hi
    rw [List.getElem_ofFn,List.getElem_map]
    simp [programs,hi']

def init := word (pins B.p (workspace B M) s B.c) (programs B M)

theorem length_le : (init s B M).length ≤ 10 * (workspace B M + 1) := by
  let F := programs B M
  have nice (j) : (F j).length ≤ 1 ∧ ∀ t ∈ F j, t.literals.length ≤ 1 := by
    unfold F programs
    cases e : (expressions B M)[j.val]? with
    | none => simp
    | some l =>
      have m := List.mem_of_getElem? e
      simp only [expressions,List.mem_append,List.mem_map,List.mem_ofFn] at m
      rcases m with ((⟨b,_,rfl⟩ | ⟨i,rfl⟩) | ⟨b,_,rfl⟩)
      · cases b <;> simp [constant]
      · simp [copy]
      · cases b <;> simp [constant]
  refine (ReversibleTransducerLogic.word_length _ F 1 (fun j => (nice j).2)).trans ?_
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun j _ => (nice j).1)
  simpa using Nat.mul_le_mul_left 10 bound

theorem written (h : Bits B.c) (a : Bits B.p) :
    ReversibleTransducerLogic.apply (pins B.p (workspace B M) s B.c) (programs B M)
        (Fin.append (Fin.append a (fun _ => false)) h) =
      Fin.append (Fin.append a
        (field (bits (workspace B M) (initTrace B M h)) (fun _ : Fin s => false))) h := by
  let L := pins B.p (workspace B M) s B.c
  let x : Bits (total B.p (workspace B M) s B.c) := Fin.append (Fin.append a (fun _ => false)) h
  have rd : read L x = h := by
    funext i
    simp [L,pins,ReversibleTransducerLogic.read,x]
  funext i
  refine Fin.addCases (fun j => ?_) (fun t => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun k => ?_) j
    · rw [apply_other]
      · simp
      · intro t e
        have h := congrArg Fin.val e
        simp only [pins,out,Function.Embedding.coeFn_mk,Fin.val_natAdd,Fin.val_castAdd] at h
        omega
    · refine Fin.addCases (fun j => ?_) (fun b => ?_) k
      · have eq := apply_output L (programs B M) x j
        rw [rd, show x (L.output j) = false by simp [x,L,pins,out],Bool.false_xor] at eq
        rw [Fin.append_left, Fin.append_right, field,pack,Fin.append_left]
        exact eq.trans (congrFun (programs_eval B M h) j)
      · rw [apply_other]
        · refine Fin.addCases (fun c => ?_) (fun z => ?_) b <;> simp [field,pack]
        · intro t e
          have h := congrArg Fin.val e
          simp only [pins,out,Function.Embedding.coeFn_mk,Fin.val_natAdd,Fin.val_castAdd] at h
          omega
  · rw [apply_other]
    · simp
    · exact fun j => L.input_ne_output t j

theorem prepared {d : ℕ} (dim : d = 2^B.p) (h : Bits B.c) :
    run (init s B M) * insert (blank dim (width (workspace B M) s) h) =
      insert (seat B.p (workspace B M) s B.c h) *
        insert (CoherentSimulationStage.state B M dim.symm h []) := by
  rw [CoherentSimulationStage.state,CoherentSimulationShape.atState,seat_place]
  ext i j : 1
  obtain ⟨a,rfl⟩ := (basis _).surjective i
  rw [Matrix.mul_apply]
  simp only [ProverResponseLaw.insert, mul_ite,mul_one,mul_zero, Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    blank,load,Function.Embedding.coeFn_mk,frame,init,entry,written,Equiv.apply_eq_iff_eq]
  rfl

end
end OwfCommit.PivotCircuitInit
