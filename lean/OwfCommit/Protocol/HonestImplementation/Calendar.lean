import OwfCommit.Protocol.HonestImplementation.Levels

/-! Exact lengths of both phase schedules and the receiver tape, including all triangular row blocks. -/
namespace OwfCommit.HonestImplementationCalendar

open NativeHonestTree NativeTape NativeTape.Reader NativeTreeProtocol ThresholdParameters
open HonestOpening TwoPhaseCommitment
open HonestImplementationLevels
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem triangular (m k : ℕ) :
    2*(rowTape m k).width + m = m * (2*k+m) := by
  induction m with
  | zero => simp [rowTape,Reader.pure]
  | succ m ih =>
    change 2*((k+m)+(rowTape m k).width)+(m+1) = _
    nlinarith

def rowBits (m k : ℕ) := (m*(2*k+m)-m)/2

theorem row_eq (m k : ℕ) : (rowTape m k).width = rowBits m k := by
  rw [rowBits,← triangular,Nat.add_sub_cancel]
  omega

def exchange (a b : ℕ) := 2*(7*a-b)
def coins (a b : ℕ) := rowBits (7*a-b) b

def charge (v : ℕ → ℕ → ℕ) (p : NodeSpec) := v p.inputWidth p.outputWidth

def line (v : ℕ → ℕ → ℕ) (n d j : ℕ) :=
  v (if j = 0 then inputWidth n d else 7*output n (j-1)) (output n j)

def phase (v : ℕ → ℕ → ℕ) (n d N : ℕ) :=
  N * levels (line v n d) (depth n) + v (N*k n) N

def pick (b : Bool) (v : ℕ → ℕ → ℕ) (p q : NodeSpec) :=
  if b then charge v q else charge v p

variable {n N : ℕ} (d : ℕ) (θ : Grid n N) (h : output n 0 < n) (hN : 0 < N)

theorem at_level (v : ℕ → ℕ → ℕ) (b : Bool) :
    value (pick b v) 0 (widths d θ h) = line v n d := by
  funext j
  cases j <;> cases b <;>
    simp [value,pick,line,charge,widths,sourceSpec,internal]

theorem all_levels (v : ℕ → ℕ → ℕ) (b : Bool) :
    fold (pick b v) 0 (ThresholdParameters.tree d θ h hN) = phase v n d N := by
  rw [ThresholdParameters.tree,total,at_level]
  cases b <;> rfl

theorem clocks :
    ProtocolGrid.firstClock (ThresholdParameters.tree d θ h hN) = phase exchange n d N ∧
    ProtocolGrid.secondClock (ThresholdParameters.tree d θ h hN) = phase exchange n d N := by
  let z := ThresholdParameters.tree d θ h hN
  exact ⟨(first (charge exchange) z).trans (all_levels d θ h hN exchange false),
    (second (charge exchange) z).trans (all_levels d θ h hN exchange true)⟩

theorem receiver_eq :
    (receiver (ThresholdParameters.tree d θ h hN)).width = phase coins n d N + phase coins n d N := by
  have e : rows = charge coins := by
    funext p
    exact row_eq p.challenges p.outputWidth
  let z := ThresholdParameters.tree d θ h hN
  change (table (firstSources z ++ firstParents z)).width + (table (secondOrder z)).width = _
  rw [table_cost,table_cost,e,first,second]
  exact congrArg₂ (· + ·) (all_levels d θ h hN coins false) (all_levels d θ h hN coins true)

end OwfCommit.HonestImplementationCalendar
