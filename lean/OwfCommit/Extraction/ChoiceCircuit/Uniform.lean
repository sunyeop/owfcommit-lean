import OwfCommit.Extraction.ChoiceCircuit.Codec
import OwfCommit.Recording.RepairOperations.Uniform

/-! Emit each measured word and recover the selected indices from the actual label order. The whole tape is a table of independently accessible fields. -/
namespace OwfCommit.ChoiceCircuitUniform

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmPair (pair pack)
open WordAlgorithmSequence (serial Data)
open WordAlgorithmSum (numEq)
open WordAlgorithmLoop WordAlgorithmTable
open GateArithmeticTable (room source extended index)
open WordAlgorithmPredicate (branch natLt)
open ResponseSamplerData (Serves Access Slots)
open ResponseSamplerOption (encode)
open TargetReductionSchedule (Num)
open NativeIHSource (Choice sampleChoice)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open RepairOperation (uniform_draw uniform_position uniform_slot coins route tapeRoute)
open ChoiceCircuitCodec (cells)
open WordAlgorithmSum (logTwo)

variable {X : Type} {r p k n a b m : X → ℕ} {u : X → Word}

theorem width (H : Fits r u) (N : Num r u n) (power : ∀ x, 2^a x = n x) : Num r u a := by
  apply numEq (logTwo H N)
  intro x
  rw [← power, Nat.clog_pow _ _ Nat.one_lt_two]

theorem position (H : Fits r u) (P : Num r u p) (K : Num r u k)
    (N : Num r u n) (power : ∀ x, 2^a x = n x) :
    Serves r u (fun x => coins (p x) (k x) (route (power x))) (fun _ => 1)
      (fun _ i => ones i.val) := by
  have A := width H N power
  constructor
  · intro Y s v q h G B _
    exact (uniform_draw (h := h) (fun i => route (power (q i))) G.fit (G.get P)
      (G.get A) ⟨G.get K,B.count,B.data⟩).1
  · intro Y s v q h G B _
    exact uniform_position (h := h) (fun i => power (q i)) G.fit (G.get P)
      (G.get A) (G.get N) ⟨G.get K,B.count,B.data⟩

theorem collect (H : Fits r u) (P : Num r u p) (K : Num r u k)
    (N : Num r u n) (M : Num r u m) (power : ∀ x, 2^b x = m x)
    {h : ∀ x, List (Bits (k x))} (D : Slots r u h) :
    Data r u (fun _ => ones)
      (fun x => cells ((coins (p x) (k x) (tapeRoute (n x) (power x))).output (h x))) := by
  let entries := fun x => (coins (p x) (k x) (tapeRoute (n x) (power x))).output (h x)
  let count := fun x => (cells (entries x)).length
  have eq (x) : count x = n x := List.length_ofFn
  have C : Num r u count := numEq N (fun x => (eq x).symm)
  apply WordAlgorithmSequence.build H C
  let q := fun y : Range count => y.1
  have G : Access r u (source count r) (extended count u) q :=
    ⟨room H C,(self r).restrict _,WordAlgorithmPair.tail (room H C)⟩
  let i := fun y : Range count => Fin.cast (eq (q y)) y.2
  have I : Num (source count r) (extended count u) (fun y => (i y).val) := index H C
  apply (uniform_slot (h := fun y => h (q y)) (fun y => power (q y)) i G.fit
    (G.get P) (G.get (width H M power)) (G.get N) (G.get M) I
    ⟨G.get K,G.get D.count,G.get D.data⟩).output
  intro y
  simp [cells,digits,i,q]
  rfl

theorem tape (H : Fits r u) (P : Num r u p) (K : Num r u k)
    (N : Num r u n) (M : Num r u m) (power : ∀ x, 2^b x = m x) :
    Serves r u (fun x => coins (p x) (k x) (tapeRoute (n x) (power x))) (fun _ => 1)
      (fun _ t => serial ones (cells t)) where
  command q h G B _ :=
    (uniform_draw (h := h) (fun i => tapeRoute (n (q i)) (power (q i))) G.fit (G.get P)
      (G.get (times H N (width H M power))) ⟨G.get K,B.count,B.data⟩).1
  output q _ G B _ := collect G.fit (G.get P) (G.get K) (G.get N) (G.get M)
    (fun y => power (q y)) B

end
end OwfCommit.ChoiceCircuitUniform
