import OwfCommit.Circuits.Realization.NativeGateDispatch

/-! Uniform size bounds for the validator and opcode dispatcher. The minimum
accepted width can depend arbitrarily on public data, since it only removes
edges from the validation graph. -/
namespace OwfCommit.NativeGateBounds

open HonestArgumentCost (Polynomial)
open private OwfCommit.HonestTapeCost.Poly.mono OwfCommit.HonestTapeCost.Poly.constant
  OwfCommit.HonestTapeCost.Poly.add OwfCommit.HonestTapeCost.Poly.mul
  OwfCommit.HonestTapeCost.Poly.pow from OwfCommit.Trees.HonestTapeCost

local notation "plus" => OwfCommit.HonestTapeCost.Poly.add
local notation "times" => OwfCommit.HonestTapeCost.Poly.mul
local notation "constP" => OwfCommit.HonestTapeCost.Poly.constant
local notation "power" => OwfCommit.HonestTapeCost.Poly.pow

theorem layer {m : ℕ → ℕ} (width : Polynomial m) : Polynomial (fun n => NativeGateValidation.layerBound (m n)) := by
  have one := plus width (constP 1)
  have vertices := plus (times one (constP 5)) (constP 1)
  have square := times width width
  have dictionary := times (constP 2) (plus (plus (times (constP 3) width) square) (times width square))
  have edges := times one (plus (constP 4) (times (constP 3) dictionary))
  exact plus (plus width width) (plus (times one vertices) (plus (times one edges) (times one vertices)))

theorem checking {m : ℕ → ℕ} (lower : ℕ → ℕ) (width : Polynomial m) :
    Polynomial (fun n => (NativeGateValidation.word (m n) (lower n)).length) := by
  refine OwfCommit.HonestTapeCost.Poly.mono ?_ (fun n => NativeGateValidation.word_length (m n) (lower n))
  have big := layer width
  have cost := plus (times (constP 2) big) (power (plus big (constP 1)) 3)
  have rounds := plus (times (constP 2) width) (constP 1)
  exact plus (times (constP 2) (plus (times cost big) (times rounds (times cost (times big (constP 2))))))
    (times cost (constP 2))

theorem checkerSpace {m : ℕ → ℕ} (lower : ℕ → ℕ) (width : Polynomial m) :
    Polynomial (fun n => NativeGateValidation.qubits (m n) (lower n)) := by
  have upper (n : ℕ) : NativeGateValidation.qubits (m n) (lower n) ≤
      (m n+m n)+(2*m n+1+1)*NativeGateValidation.layerBound (m n)+1+1 := by
    unfold NativeGateValidation.qubits LiteralPathCircuit.qubits ReversibleTransducerSchedule.size
      LiteralPathCircuit.width LiteralPathCircuit.inputWidth NativeGateValidation.layerBound
    gcongr
    exact DeclaredWidthValidator.count _ _
  refine OwfCommit.HonestTapeCost.Poly.mono ?_ upper
  have steps := plus (plus (times (constP 2) width) (constP 1)) (constP 1)
  exact plus (plus (plus (plus width width) (times steps (layer width))) (constP 1)) (constP 1)

theorem decode {m q : ℕ → ℕ} (bytes : Polynomial m) (width : Polynomial q) :
    Polynomial (fun n => (ValidatedAdaptiveWord.word (q n) (m n)).length) := by
  refine OwfCommit.HonestTapeCost.Poly.mono ?_ (fun n => ValidatedAdaptiveWord.word_length (q n) (m n))
  have scan := plus (times (constP 2) (plus bytes (constP 2))) (power (plus bytes (constP 3)) 3)
  have address := plus (constP 5) (times (constP 3) width)
  have slot := plus (times (constP 2) (plus (times (constP 2) address) (power (plus address (constP 1)) 3))) (constP 64)
  have square := times width width
  have dictionary := times (constP 2) (plus (plus (times (constP 3) width) square) (times width square))
  have flags := times (constP 2) (plus (constP 2) (times (constP 33738) bytes))
  exact times (constP 64) (plus (times (constP 2) (times scan (times bytes bytes)))
    (plus flags (times (times slot dictionary) bytes)))

theorem decodeSpace {q m : ℕ → ℕ} (bytes : Polynomial m) (width : Polynomial q) :
    Polynomial (fun n => GatePayloadHeaderExecution.total (q n) (m n)+2) := by
  unfold GatePayloadHeaderExecution.total OpcodeBoundariesPhysical.width
    OpcodeBoundariesPhysical.payloadWidth OpcodeBoundariesPhysical.workspace
  have space := plus (plus (times (plus bytes (constP 1)) (constP 16)) bytes) (constP 1)
  exact plus (plus (plus (plus width (plus bytes bytes)) space) (plus bytes (constP 1))) (constP 2)

theorem dispatch {q m : ℕ → ℕ} (lower : ℕ → ℕ) (bytes : Polynomial m) (width : Polynomial q) :
    Polynomial (fun n => (NativeGateDispatch.word (q n) (m n) (lower n)).length) :=
  OwfCommit.HonestTapeCost.Poly.mono
    (plus (times (constP 2) (plus (checking lower bytes) (times (constP 10) (plus bytes (constP 1)))))
      (decode bytes width)) (fun n => NativeGateDispatch.word_length (q n) (m n) (lower n))

theorem dispatchSpace {q m : ℕ → ℕ} (lower : ℕ → ℕ) (bytes : Polynomial m) (width : Polynomial q) :
    Polynomial (fun n => NativeGateDispatch.width (q n) (m n) (lower n)) :=
  plus (checkerSpace lower bytes) (decodeSpace bytes width)

end OwfCommit.NativeGateBounds
