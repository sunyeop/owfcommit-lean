import V19NativeGateDispatch

/-! Uniform size bounds for the validator and opcode dispatcher. The minimum
accepted width can depend arbitrarily on public data, since it only removes
edges from the validation graph. -/
namespace OwfCommit.V19NativeGateBounds

open HonestArgumentCost (Polynomial)
open private OwfCommit.V19HonestTapeCost.Poly.mono OwfCommit.V19HonestTapeCost.Poly.constant
  OwfCommit.V19HonestTapeCost.Poly.add OwfCommit.V19HonestTapeCost.Poly.mul
  OwfCommit.V19HonestTapeCost.Poly.pow from V19HonestTapeCost

local notation "plus" => OwfCommit.V19HonestTapeCost.Poly.add
local notation "times" => OwfCommit.V19HonestTapeCost.Poly.mul
local notation "constP" => OwfCommit.V19HonestTapeCost.Poly.constant
local notation "power" => OwfCommit.V19HonestTapeCost.Poly.pow

theorem layer {m : ℕ → ℕ} (width : Polynomial m) : Polynomial (fun n => V19NativeGateValidation.layerBound (m n)) := by
  have one := plus width (constP 1)
  have vertices := plus (times one (constP 5)) (constP 1)
  have square := times width width
  have dictionary := times (constP 2) (plus (plus (times (constP 3) width) square) (times width square))
  have edges := times one (plus (constP 4) (times (constP 3) dictionary))
  exact plus (plus width width) (plus (times one vertices) (plus (times one edges) (times one vertices)))

theorem checking {m : ℕ → ℕ} (lower : ℕ → ℕ) (width : Polynomial m) :
    Polynomial (fun n => (V19NativeGateValidation.word (m n) (lower n)).length) := by
  refine OwfCommit.V19HonestTapeCost.Poly.mono ?_ (fun n => V19NativeGateValidation.word_length (m n) (lower n))
  have big := layer width
  have cost := plus (times (constP 2) big) (power (plus big (constP 1)) 3)
  have rounds := plus (times (constP 2) width) (constP 1)
  exact plus (times (constP 2) (plus (times cost big) (times rounds (times cost (times big (constP 2))))))
    (times cost (constP 2))

theorem checkerSpace {m : ℕ → ℕ} (lower : ℕ → ℕ) (width : Polynomial m) :
    Polynomial (fun n => V19NativeGateValidation.qubits (m n) (lower n)) := by
  have upper (n : ℕ) : V19NativeGateValidation.qubits (m n) (lower n) ≤
      (m n+m n)+(2*m n+1+1)*V19NativeGateValidation.layerBound (m n)+1+1 := by
    unfold V19NativeGateValidation.qubits V19LiteralPathCircuit.qubits V19ReversibleTransducerSchedule.size
      V19LiteralPathCircuit.width V19LiteralPathCircuit.inputWidth V19NativeGateValidation.layerBound
    gcongr
    exact V19DeclaredWidthValidator.count _ _
  refine OwfCommit.V19HonestTapeCost.Poly.mono ?_ upper
  have steps := plus (plus (times (constP 2) width) (constP 1)) (constP 1)
  exact plus (plus (plus (plus width width) (times steps (layer width))) (constP 1)) (constP 1)

theorem decode {m q : ℕ → ℕ} (bytes : Polynomial m) (width : Polynomial q) :
    Polynomial (fun n => (V19ValidatedAdaptiveWord.word (q n) (m n)).length) := by
  refine OwfCommit.V19HonestTapeCost.Poly.mono ?_ (fun n => V19ValidatedAdaptiveWord.word_length (q n) (m n))
  have scan := plus (times (constP 2) (plus bytes (constP 2))) (power (plus bytes (constP 3)) 3)
  have address := plus (constP 5) (times (constP 3) width)
  have slot := plus (times (constP 2) (plus (times (constP 2) address) (power (plus address (constP 1)) 3))) (constP 64)
  have square := times width width
  have dictionary := times (constP 2) (plus (plus (times (constP 3) width) square) (times width square))
  have flags := times (constP 2) (plus (constP 2) (times (constP 33738) bytes))
  exact times (constP 64) (plus (times (constP 2) (times scan (times bytes bytes)))
    (plus flags (times (times slot dictionary) bytes)))

theorem decodeSpace {q m : ℕ → ℕ} (bytes : Polynomial m) (width : Polynomial q) :
    Polynomial (fun n => V19GatePayloadHeaderExecution.total (q n) (m n)+2) := by
  unfold V19GatePayloadHeaderExecution.total V19OpcodeBoundariesPhysical.width
    V19OpcodeBoundariesPhysical.payloadWidth V19OpcodeBoundariesPhysical.workspace
  have space := plus (plus (times (plus bytes (constP 1)) (constP 16)) bytes) (constP 1)
  exact plus (plus (plus (plus width (plus bytes bytes)) space) (plus bytes (constP 1))) (constP 2)

theorem dispatch {q m : ℕ → ℕ} (lower : ℕ → ℕ) (bytes : Polynomial m) (width : Polynomial q) :
    Polynomial (fun n => (V19NativeGateDispatch.word (q n) (m n) (lower n)).length) :=
  OwfCommit.V19HonestTapeCost.Poly.mono
    (plus (times (constP 2) (plus (checking lower bytes) (times (constP 10) (plus bytes (constP 1)))))
      (decode bytes width)) (fun n => V19NativeGateDispatch.word_length (q n) (m n) (lower n))

theorem dispatchSpace {q m : ℕ → ℕ} (lower : ℕ → ℕ) (bytes : Polynomial m) (width : Polynomial q) :
    Polynomial (fun n => V19NativeGateDispatch.width (q n) (m n) (lower n)) :=
  plus (checkerSpace lower bytes) (decodeSpace bytes width)

end OwfCommit.V19NativeGateBounds
