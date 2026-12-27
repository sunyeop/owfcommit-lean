import OwfCommit.Extraction.CandidateCheck.Plan
import OwfCommit.Recording.RepairOperations.Available
import OwfCommit.Extraction.ChoiceCircuit.Codec

/-! Generate the two reads and both clocked intervals from local
uniform controllers and the encoded public choice. -/
namespace OwfCommit.CandidateCheck

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmGrowth
open WordAlgorithmFlush WordAlgorithmRelease WordAlgorithmMul
open MeasuredProgramPlan (Plan)
open ResponseSamplerData (Access Serves)
open ResponseSamplerCompose (thenDo fixed)
open ResponseSamplerOption (encode)
open ResponseSamplerLocal (constant bind)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false

open RepairOperation
open MeasuredProgramSpec (record)
open WordAlgorithmSlice (take drop)
open WordAlgorithmSub (minus)
open WordAlgorithmPredicate (iteWord natEq)
open ChoiceCircuitCodec (save)
open GateArithmeticPacket (cat)
open NativeIHSource (Choice)
open WordAlgorithmBit (uniformBits)

variable {X : Type} {r k n p m l g T sites : X → ℕ} {u : X → Word}
  (A : ∀ x, Scheme (Bits (n x)) (m x) (l x) (g x) (2^(p x)) (k x))
  (B : ∀ x, Build (T x) (m x) (l x) (g x) (p x) (k x))

def encoded {w : ℕ} (z : Bool × Option (Bits w)) : Word := z.1 :: record z.2

structure Controller (r : X → ℕ) (u : X → Word) : Prop where
  available : Available B r u
  same : ∀ x, (A x).steps = (B x).script.steps
  size : Computes r u (digits n)
  firstTime : Computes r u (digits fun x => (A x).firstTime)
  lastTime : Computes r u (digits fun x => (A x).lastTime)
  last : Serves r u (fun x => (A x).last) (fun x => (A x).lastTime) (fun _ => record)
  first : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (a : Y → X)
      (e : ∀ i, Fin (l (a i))) (c : ∀ i, Fin (m (a i))) (z : ∀ i, Fin (g (a i))),
    Access r u s v a → Computes s v (digits fun i => (e i).val) →
    Computes s v (digits fun i => (c i).val) →
    Computes s v (fun i => List.ofFn ((route (B (a i)).seedEq).symm (z i))) →
    Serves s v (fun i => (A (a i)).first (e i) (c i) (z i))
      (fun i => (A (a i)).firstTime) (fun _ => encoded)

variable {A B} {pick : ∀ x, Choice (T x) (sites x) (m x)}

theorem noneCode (fit : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (fun x => record (none : Option (Bits (n x)))) := by
  apply (cat fit (literal fit [false]) (uniformBits fit N false)).output
  intro x
  simp [record,List.ofFn_const]

theorem publicSlot {i : X → ℕ} (fit : Fits r u) (P : Computes r u (fun x => save (pick x)))
    (I : Computes r u (digits i)) (le : ∀ x, i x < T x) :
    Computes r u (digits fun x => (Scheme.publicTape (pick x) (i x)).val) := by
  obtain ⟨L,R,C,_⟩ := ChoiceCircuitCodec.read fit P
  let j := fun x => (⟨i x,le x⟩ : Fin (T x))
  have S := ChoiceCircuitCodec.tape (i := j) fit P I
  apply (iteWord fit (natEq fit I L) C (iteWord fit (natEq fit I R) C S)).output
  intro x
  have eq : Scheme.publicTape (pick x) (i x) = (pick x).schedule (j x) :=
    dite_eq_left (le x)
  by_cases a : i x = (pick x).slots.1.val
  · rw [ite_eq_left a]
    simp only [digits,eq,show j x = (pick x).slots.1 from Fin.ext a,Choice.schedule_first]
  rw [ite_eq_right a]
  by_cases b : i x = (pick x).slots.2.val
  · rw [ite_eq_left b]
    simp only [digits,eq,show j x = (pick x).slots.2 from Fin.ext b,Choice.schedule_last]
  have a' : j x ≠ (pick x).slots.1 := fun h => a (congrArg Fin.val h)
  have b' : j x ≠ (pick x).slots.2 := fun h => b (congrArg Fin.val h)
  rw [ite_eq_right b]
  simp only [digits,eq,Choice.schedule,SourceStopExecution.force,Function.update_of_ne a',
    Function.update_of_ne b']

theorem Controller.stride (H : Controller A B r u) (fit : Fits r u) :
    Computes r u (digits fun x => (A x).steps.cost) := by
  simp only [H.same]
  exact plus fit H.available.estimateTime (plus fit (number fit 1) H.available.operationTime)

theorem Controller.beginClock (H : Controller A B r u) (fit : Fits r u) :
    Computes r u (digits fun x => (A x).beginTime) := by
  simp only [Scheme.beginTime,H.same]
  exact plus fit H.available.estimateTime (plus fit (number fit 1) H.firstTime)

theorem Controller.duration (H : Controller A B r u) (fit : Fits r u) :
    Computes r u (digits fun x => (A x).time (T x)) := by
  apply plus fit (times fit H.available.count (H.stride fit))
  apply plus fit (H.beginClock fit)
  simp only [Scheme.endTime,H.same]
  exact plus fit H.available.estimateTime H.lastTime

theorem Controller.endRead (H : Controller A B r u) :
    Serves r u (fun x => (A x).endRead) (fun x => (A x).endTime)
      (fun _ => record) := by
  simp only [Scheme.endRead,Scheme.endTime,H.same]
  apply thenDo _ H.available.estimate H.available.width H.available.estimateTime
  intro Y s v a h R _ _ E
  have b := (take R.fit E (number R.fit 1)).output
    (w := fun i => [((B (a i)).estimate.output (h i)).isSome])
    (fun i => by cases (B (a i)).estimate.output (h i) <;> rfl)
  apply choosePlan b (H.last.pull R)
  exact fixed (noneCode R.fit (R.get H.size))

theorem Controller.beginRead (H : Controller A B r u)
    (c : ∀ x, Fin (m x)) (C : Computes r u (digits fun x => (c x).val)) :
    Serves r u (fun x => (A x).beginRead (c x)) (fun x => (A x).beginTime)
      (fun _ => encoded) := by
  simp only [Scheme.beginRead,Scheme.beginTime,H.same]
  apply thenDo _ H.available.estimate H.available.width H.available.estimateTime
  intro Y s v a h R _ _ E
  let o := fun j => (B (a j)).estimate.output (h j)
  apply ResponseSamplerOption.serves (o := o)
    (e := fun j (e : Fin (l (a j))) => digits (fun _ : Unit => e.val) ()) R.fit E
  · intro Z t w p f G eq F
    unfold o at eq
    simp only [eq]
    let M := R.trans G
    apply thenDo _ (H.available.seed.pull M) (M.get H.available.width) (number M.fit 1)
    intro Z' t' w' p' z L _ _ K
    exact H.first _ (fun i => f (p' i)) (fun i => c (a (p (p' i)))) _
      (M.trans L) (L.get F) (L.get (M.get C)) K
  · intro Z t w p G eq
    unfold o at eq
    simp only [eq]
    exact fixed (cat G.fit (literal G.fit [false]) (noneCode G.fit ((R.trans G).get H.size)))

end
end OwfCommit.CandidateCheck
