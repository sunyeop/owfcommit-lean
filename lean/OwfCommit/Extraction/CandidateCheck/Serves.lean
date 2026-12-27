import OwfCommit.Extraction.CandidateCheck.Controller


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


variable {A B} {pick : ∀ x, Choice (T x) (sites x) (m x)}

theorem Controller.travel (H : Controller A B r u) (fit : Fits r u)
    (P : Computes r u (fun x => save (pick x))) {j b t : X → ℕ}
    (J : Computes r u (digits j)) (off : Computes r u (digits b))
    (le : ∀ x, b x + j x ≤ T x)
    {Q : ∀ x, Plan (Option (Bits (n x))) (2^p x) (k x)}
    (tail : Serves r u Q t (fun _ => record)) :
    Serves r u (fun x => (A x).travel (fun i => Scheme.publicTape (pick x) (b x + i)) (j x) (Q x))
      (fun x => j x * (A x).steps.cost + t x) (fun _ => record) := by
  let tape := fun x i => Scheme.publicTape (pick x) (b x+i)
  have stride := H.stride fit
  have walk : Serves r u (fun x => (A x).walk (tape x) (j x))
      (fun x => j x*(A x).steps.cost) (fun _ y => [y]) := by
    apply counted (step := fun x i => (A x).steps.step (tape x i)) fit J H.available.width stride
    intro Y s v a i R valid I
    have good y : b (a y)+i y < T (a y) :=
      (Nat.add_lt_add_left (valid y) _).trans_le (le _)
    simp only [H.same]
    exact H.available.step a _ R (publicSlot R.fit (R.get P) (plus R.fit (R.get off) I) good)
  apply thenDo _ walk H.available.width (times fit J stride)
  intro Y s v a h R _ _ flag
  apply choosePlan flag (tail.pull R)
  exact fixed (noneCode R.fit (R.get H.size))

theorem Controller.middle (H : Controller A B r u) (fit : Fits r u)
    (P : Computes r u (fun x => save (pick x))) :
    Serves r u (fun x => (A x).middle (pick x).source
      (fun i => Scheme.publicTape (pick x) ((pick x).slots.1.val+1+i))
      (Scheme.gap (pick x)))
      (fun x => (A x).beginTime +
        (Scheme.gap (pick x)*(A x).steps.cost + (A x).endTime))
      (fun _ => record) := by
  obtain ⟨L,R,C,_⟩ := ChoiceCircuitCodec.read fit P
  have off := plus fit L (number fit 1)
  have J := minus fit R off
  have le (x) : (pick x).slots.1.val+1+Scheme.gap (pick x) ≤ T x := by
    have ord := (pick x).ordered
    unfold Scheme.gap
    omega

  have tail := H.travel fit P J off le H.endRead
  apply thenDo _ (H.beginRead _ C) H.available.width (H.beginClock fit)
  intro Y s v a h B' _ _ E
  have flag := take B'.fit E (number B'.fit 1)
  let o := fun i => ((A (a i)).beginRead (pick (a i)).source).output (h i)
  apply choosePlan (b := fun i => (o i).1) flag (tail.pull B')
  apply fixed
  exact drop B'.fit E (number B'.fit 1)

theorem Controller.serves (H : Controller A B r u) (fit : Fits r u)
    (P : Computes r u (fun x => save (pick x))) :
    Serves r u (fun x => (A x).plan (pick x)) (fun x => (A x).time (T x)) (fun _ => record) := by
  obtain ⟨L,R,_,_⟩ := ChoiceCircuitCodec.read fit P
  have J := minus fit R (plus fit L (number fit 1))
  have le (x) : 0+(pick x).slots.1.val ≤ T x := by omega
  have core := H.travel fit P L (number fit 0) le (H.middle fit P)
  have first (x) : Scheme.publicTape (pick x) (pick x).slots.1.val = (pick x).source :=
    (dite_eq_left (pick x).slots.1.isLt).trans (pick x).schedule_first
  have E : Computes r u (digits fun x => (A x).endTime) := by
    simp only [Scheme.endTime,H.same]
    exact plus fit H.available.estimateTime H.lastTime
  have S := H.stride fit
  have d := plus fit (times fit L S)
    (plus fit (H.beginClock fit) (plus fit (times fit J S) E))
  have time (x) := (A x).timeEq (pick x)
  simp only [Nat.zero_add] at core
  simp only [time,Scheme.plan,Scheme.core,first]
  apply thenDo _ core H.available.width d
  intro Y s v a h G _ _ O
  exact fixed O

end
end OwfCommit.CandidateCheck
