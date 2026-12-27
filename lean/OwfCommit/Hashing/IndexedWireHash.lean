import OwfCommit.OneWayness.FairTapeMachine
import OwfCommit.Circuits.Gates.GateStream
import OwfCommit.Hashing.PublicHashKey
import OwfCommit.Machines.UniformWordMachine
import OwfCommit.Model.UniformPublicStop

/-!
The evaluator reads the serialized public index and a block shifted by XOR. The
correctness proof identifies the index with an abstract key. Evaluating the target hash
requires only the serialized input.
-/
namespace OwfCommit.IndexedWireHash

open NativeTargetHash PublicHashKey TwoPhaseCommitment ShiftedTargetHash
open FairTapeMachine (WidthCode)
open UniformWordMachine (Machine)
open InteractiveHashing

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

def baseQuery {a b : ℕ} (n : ℕ) (key : Bits a) (x : Bits b) : Message :=
  GateStream.unary n ++ List.ofFn key ++ List.ofFn x

/-- The only hash primitive takes the public index as bits. Separate finite
width controllers supply framing and the number of blocks. -/
structure Code {F : Family} (I : Index F) where
  base : Machine
  indexWidth : WidthCode I.length
  inputWidth : WidthCode F.input
  outputWidth : WidthCode F.output
  computes : ∀ n (key : Bits (I.length n)) (x : Bits (F.input n)),
    ∃ out, base.run n (baseQuery n key x) = some out ∧
      out.output = List.ofFn (F.hash n (I.index n key) x)

/-- Reject overlong input by inspecting one extra cell. -/
def decodePrefix (w : ℕ) (word : Message) : Option (Bits w) :=
  decodeBits w (word.take (w+1))

theorem decodePrefix_eq (w : ℕ) (word : Message) : decodePrefix w word = decodeBits w word := by
  unfold decodePrefix
  by_cases le : word.length ≤ w+1
  · rw [List.take_of_length_le le]
  · have other : word.length ≠ w := by omega
    have pref : (word.take (w+1)).length ≠ w := by
      rw [List.length_take,min_eq_left (by omega : w+1 ≤ word.length)]
      omega
    simp only [decodeBits,dite_eq_right other,dite_eq_right pref]

def evaluateBlock {a b : ℕ} (M : Machine) (n output : ℕ) (key : Bits a) (x : Bits b) : Bits output :=
  (((M.run n (baseQuery n key x)).bind fun out => decodePrefix output out.output)).getD (fun _ => false)

@[simp] theorem block_eq {F : Family} {I : Index F} (C : Code I) (n : ℕ)
    (key : Bits (I.length n)) (x : Bits (F.input n)) :
    evaluateBlock C.base n (F.output n) key x = F.hash n (I.index n key) x := by
  obtain ⟨out,run,body⟩ := C.computes n key x
  simp [evaluateBlock,run,body,decodePrefix_eq]

/-- The finite composition uses bounded decoding, bit selection and XOR,
one call of the same base table per block, and row-major output wiring. -/
def evaluateAt (M : Machine) (n a b output copies : ℕ) (key data : Message) : Message :=
  match decodePrefix (a+b) key,decodePrefix (copies*b) data with
  | some key,some x =>
    let (index,shiftBits) := splitTape a b key
    let hashes := Vector.ofFn (fun i : Fin copies =>
      evaluateBlock M n output index (ShiftedTargetHash.shift (pack.symm x i) shiftBits))
    List.ofFn (pack fun i : Fin copies => hashes[i.val]'i.isLt)
  | _,_ => List.replicate (copies*output) false

def run {F : Family} {I : Index F} (C : Code I) (n : ℕ) (key data : Message) : Message :=
  let a := (C.indexWidth.execute n).1
  let b := (C.inputWidth.execute n).1
  let out := (C.outputWidth.execute n).1
  let count := (FairTapeMachine.WidthProgram.ceiling n (b-out)).1
  evaluateAt C.base n a b out count key data

private theorem blockCount (n b output : ℕ) :
    (FairTapeMachine.WidthProgram.ceiling n (b-output)).1 = compressionCopies n b output :=
  FairTapeMachine.WidthProgram.ceiling_result _ _

theorem run_eq {F : Family} {I : Index F} (C : Code I) (n : ℕ) (key data : Message) :
    run C n key data = I.wire.target n key data := by
  simp only [run,WidthCode.result,blockCount]
  unfold evaluateAt ProtocolGrid.KeyWire.target
  simp only [decodePrefix_eq,PublicHashKey.Index.wire]
  cases parsedKey : decodeBits (I.length n+F.input n) key <;>
    cases parsedData : decodeBits (F.width n) data
  all_goals try rfl
  dsimp only
  rw [Family.shiftedHash]
  congr 2
  funext i
  simp only [Vector.getElem_ofFn,block_eq]
  rfl

theorem copyLimit (F : Family) (n : ℕ) : F.copies n ≤ n+1 := by
  unfold Family.copies compressionCopies
  apply (ceilDiv_le_iff_le_mul (Nat.sub_pos_of_lt (F.compresses n))).mpr
  have one : 1 ≤ F.input n-F.output n := Nat.sub_pos_of_lt (F.compresses n)
  have bigger := Nat.mul_le_mul_right (n+1) one
  exact (Nat.le_succ n).trans (by simpa only [Nat.one_mul] using bigger)

/-- The table itself bounds the length of every emitted base hash. -/
theorem output_le_fuel {F : Family} {I : Index F} (C : Code I) (n : ℕ) : F.output n ≤ C.base.fuel n := by
  obtain ⟨out,ran,body⟩ := C.computes n (fun _ => false) (fun _ => false)
  rw [← List.length_ofFn (f := F.hash n (I.index n (fun _ => false)) (fun _ => false)),← body]
  obtain ⟨h,k⟩ := C.base.run_bounds ran
  exact h.trans k

/-- Budget the public width computations, bounded input scans, block
copies and shifts, fixed table calls, and row-major output assembly. -/
def compositeBudget {F : Family} {I : Index F} (C : Code I) (n : ℕ) : ℕ :=
  let index := C.indexWidth.execute n
  let input := C.inputWidth.execute n
  let output := C.outputWidth.execute n
  let blocks := FairTapeMachine.WidthProgram.ceiling n (input.1-output.1)
  let span := n+1+index.1+(blocks.1+1)*(input.1+output.1+1)
  index.2+input.2+output.2+blocks.2+(blocks.1+1)*(8*span^2+C.base.fuel n)

open private OwfCommit.HonestTapeCost.Poly.constant OwfCommit.HonestTapeCost.Poly.add
  OwfCommit.HonestTapeCost.Poly.mul OwfCommit.HonestTapeCost.Poly.mono from OwfCommit.Trees.HonestTapeCost

theorem compositeBudget_polynomial {F : Family} {I : Index F} (C : Code I)
    (index : HonestArgumentCost.Polynomial I.length) (input : HonestArgumentCost.Polynomial F.input) :
    HonestArgumentCost.Polynomial (compositeBudget C) := by
  let polyAdd := @OwfCommit.HonestTapeCost.Poly.add
  let polyMul := @OwfCommit.HonestTapeCost.Poly.mul
  let polyMono := @OwfCommit.HonestTapeCost.Poly.mono
  let c := OwfCommit.HonestTapeCost.Poly.constant
  have length : HonestArgumentCost.Polynomial (fun n => n+1) := ⟨1,1,by simp⟩
  have next : HonestArgumentCost.Polynomial (fun n => n+2) := by
    simpa only [Nat.add_assoc] using polyAdd length (c 1)
  have fuel : HonestArgumentCost.Polynomial C.base.fuel := ⟨_,_,fun _ => le_rfl⟩
  have out : HonestArgumentCost.Polynomial F.output := polyMono fuel (output_le_fuel C)
  have count : HonestArgumentCost.Polynomial (fun n => F.copies n+1) :=
    polyMono next (fun n => Nat.succ_le_succ (copyLimit F n))
  have ceiling : HonestArgumentCost.Polynomial
      (fun n => (FairTapeMachine.WidthProgram.ceiling n (F.input n-F.output n)).2) := by
    refine polyMono (polyMul (polyMul (c 3) length) (polyAdd length input)) (fun n => ?_)
    exact (FairTapeMachine.WidthProgram.ceiling_cost _ _).trans
      (Nat.mul_le_mul_left _ (by omega))
  let span n := n+1+I.length n+(F.copies n+1)*(F.input n+F.output n+1)
  have spanPoly : HonestArgumentCost.Polynomial span :=
    polyAdd (polyAdd length index) (polyMul count (polyAdd (polyAdd input out) (c 1)))
  have bound := polyAdd (polyAdd (polyAdd (polyAdd C.indexWidth.polynomial C.inputWidth.polynomial)
    C.outputWidth.polynomial) ceiling) (polyMul count (polyAdd (polyMul (c 8) (polyMul spanPoly spanPoly)) fuel))
  change HonestArgumentCost.Polynomial (fun n => compositeBudget C n)
  simpa only [compositeBudget,WidthCode.result,blockCount,span,pow_two] using bound

variable {F : Family} {I : Index F} (C : Code I) {d : ℕ → ℕ} (f : FunctionFamily d)

/-- At the chronological digest row the native honest sender invokes the
same finite composite on the received public key and its retained string. -/
theorem digest_row (n : ℕ) {r₁ r₂ sender receiver : ℕ}
    (T : TreeCode ((ProtocolGrid.schedule I.wire f).primitives n) ((ProtocolGrid.schedule I.wire f).inputPred n)
      r₁ r₂ sender receiver)
    (b : Bool) (t : Transcript) (slot : t.length = r₁+1)
    (s : Bits (((ProtocolGrid.schedule I.wire f).setup n).senderCoins sender)) :
    ((ProtocolGrid.schedule I.wire f).setup n).sendWire T b s t =
      ((((ProtocolGrid.schedule I.wire f).setup n).maskKey (r₁ := r₁) t).map
        (fun header => run C n (List.ofFn header.2) (List.ofFn (((ProtocolGrid.schedule I.wire f).setup n).sigma s)))).getD [] := by
  rw [CopySetup.sendWire,ite_eq_right (by omega : ¬ t.length < r₁),show t.length-r₁ = 1 by omega]
  simp only [run_eq,ProtocolGrid.targetWire]

end OwfCommit.IndexedWireHash
