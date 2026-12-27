import OwfCommit.Extraction.QuerySuffix.Size
import OwfCommit.Extraction.QuerySuffix.Pad
import OwfCommit.Extraction.CandidateCheck.Controller

/-! Post-query jobs always use the same clock. The checked terminal
needs size and generation certificates only for points returned by
these jobs, which obey the public length bound. -/
namespace OwfCommit.QuerySuffixRun

open ClassicalInteraction
open PublicHashKey (Index)
open SenderMachine (Program)
open HonestSuffixCode (Point point)
open ResponseSamplerOption (encode)
open SourceJobEndpoint (pre preTicks post postTicks)
open SourceJobSpace (charge)
open ProtectedMiss (sitesAt)
open TreeSourceExtraction (pivots)
open ThresholdParameters (output)
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin
open WordAlgorithmGrowth (Poly)
open WordAlgorithmMul (times)
open TargetReductionSchedule (Num)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open SenderMachine (width)
open QuerySuffixSize (ticks limit post_le post_length ticks_code)
open QuerySuffixPad (pad pad_bounded pad_serves)
open MeasuredProgramPlan (Plan Bounded)
open MeasuredProgramSpec (record)
open ResponseSamplerLocal (bind constant bounded_constant bounded_bind_of_output)
open ResponseSamplerData (Access Serves)
open ResponseSamplerCompose (thenDo fixed)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}

def stop {n D k : ℕ} (E : Point → Plan (Option (Bits n)) D k) :
    Option Point → Plan (Option (Bits n)) D k
  | none => constant none
  | some x => E x

abbrev dim (A : Program) (n left right : ℕ) := 2^(width A n + left + 2 + (right+2))

section
variable (A : Program) (I : Index F) (f : FunctionFamily d) (n k left right : ℕ)
    (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n))
    (site : Fin (sitesAt I f n)) (q : Point)

def jobs := pad left right (post A I f n k i site q) (postTicks I f n site)

variable (E : Point → Plan (Option (Bits n)) (dim A n left right) k)

def run := bind (jobs A I f n k left right i site q) (ticks I f n) (stop E)

theorem length {z : ℕ} (short : (point q).length ≤ z) (h : List (Bits k)) {x : Point}
    (hit : (jobs A I f n k left right i site q).output h = some x) :
    (point x).length ≤ limit A I f n z :=
  post_length A I f n k i site short (h.take (postTicks I f n site)) hit

theorem bounded {z t : ℕ} (short : (point q).length ≤ z)
    (fuel : A.gates.fuel n ≤ k) (cap : output n 0+pivots n (d n) ≤ k)
    (last : ∀ x, (point x).length ≤ limit A I f n z → Bounded (E x) t) :
    Bounded (run A I f n k left right i site q E) (ticks I f n+t) := by
  have ok := SourceJobEndpoint.post_bounded A I f n k i site q fuel cap
  apply bounded_bind_of_output (jobs A I f n k left right i site q) (ticks I f n) (stop E)
    (pad_bounded left right (post_le I f n site) ok)
  intro h _
  cases eq : (jobs A I f n k left right i site q).output h with
  | none => exact bounded_constant t none
  | some x => exact last x (length A I f n k left right i site q short h eq)

end

variable {I : Index F} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (A : Program)
    {X : Type} {r n k left right t z : X → ℕ} {u : X → Word}
    {i : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x))}
    {site : ∀ x, Fin (sitesAt I f (n x))} {q : X → Point}

include hf C W

theorem jobs_serves (input : Fits r u) (N : Num r u n) (K : Num r u k)
    (L : Num r u left) (R : Num r u right) (J : Num r u (fun x => (i x).val))
    (P : Num r u (fun x => (site x).val)) (Q : Computes r u (fun x => point (q x))) :
    Serves r u (fun x => jobs A I f (n x) (k x) (left x) (right x) (i x) (site x) (q x))
      (fun x => ticks I f (n x)) (fun _ => encode point) := by
  have B := SourceJobEndpoint.post_serves hf C W A (i := i) (site := site) (q := q) input N K J P Q
  have T := (SourceJobEndpoint.clocks C W (f := f) (site := site) input N P).2
  exact pad_serves (SenderCircuitUniform.sizes A input N).1 L R K T
    (fun x => post_le I f (n x) (site x)) B

theorem serves (E : ∀ x, Point → Plan (Option (Bits (n x))) (dim A (n x) (left x) (right x)) (k x))
    (input : Fits r u) (N : Num r u n) (K : Num r u k)
    (L : Num r u left) (R : Num r u right) (J : Num r u (fun x => (i x).val))
    (P : Num r u (fun x => (site x).val)) (Q : Computes r u (fun x => point (q x)))
    (short : ∀ x, (point (q x)).length ≤ z x)
    (last : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (a : Y → X) (x : Y → Point),
      Access r u s v a → Computes s v (fun y => point (x y)) →
      (∀ y, (point (x y)).length ≤ limit A I f (n (a y)) (z (a y))) →
      Serves s v (fun y => E (a y) (x y)) (fun y => t (a y)) (fun _ => record)) :
    Serves r u (fun x => run A I f (n x) (k x) (left x) (right x) (i x) (site x) (q x) (E x))
      (fun x => ticks I f (n x)+t x) (fun _ => record) := by
  have B := jobs_serves hf C W A (i := i) (site := site) (q := q) input N K L R J P Q
  apply thenDo (m := t) (fun x => stop (E x)) B K (ticks_code C W f input N)
  intro Y s v a h D _ _ U
  let value := fun y => (jobs A I f (n (a y)) (k (a y)) (left (a y)) (right (a y))
    (i (a y)) (site (a y)) (q (a y))).output (h y)
  apply ResponseSamplerOption.serves (o := value) (e := fun _ => point) D.fit U
  · intro Y' s' v' g x G eq code
    have reach (y) := length A I f (n (a (g y))) (k (a (g y))) (left (a (g y))) (right (a (g y)))
      (i (a (g y))) (site (a (g y))) (q (a (g y))) (short _) (h (g y)) (x := x y) (eq y)
    simp only [value] at eq
    simp only [eq,stop]
    exact last _ x (D.trans G) code reach
  · intro Y' s' v' g G eq
    simp only [value] at eq
    simp only [eq,stop]
    exact fixed (CandidateCheck.noneCode G.fit ((D.trans G).get N))

end
end OwfCommit.QuerySuffixRun
