import V19RowProofTransport

/-! A coherent physical query on every row value and every sender basis
state. The inverse preparation leaves the control scratch clean, even on
input vectors outside the initialized columns. -/
namespace OwfCommit.V19RowProofAction

open Matrix ClassicalInteraction SimulatorCost V19HeavyParentInstrument
open V19DecodeProofWalk (Steps)
open V19OpeningNativeControl (encoding initialized)
open V19RowProofSpec (Setup port data)
open V19RowProofExchange (exchange)
open V19RowProofColumns (reflect exchange_on)
open V19RowProofMark (mark marked enabled act unmark)
open V19RowProofPrepare (prepare)
open V19RowProofTransport (transported_gate)
open V19CHVFullSpaceNode (gate)
open ProverResponseLaw (insert)
open private OwfCommit.NativeResponseSectors.multiply_insert from NativeResponseSectors
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {p k w d : ℕ} {Q : Type} {P : Bits w → Program (Option (Bool × Q)) d}
    (S : Setup P p k)
local notation "U" => run (prepare S)
local notation "F[" h "]" => insert (marked S h)
local notation "E[" b "]" => insert (encoding (q := p+k+w) b)
local notation "K" => run (exchange p k w)
local notation "R" => reflect S.dim k w

theorem inverse (b : Bool) :
    Uᴴ * E[b] = E[b] * (if b then (run S.init)ᴴ else 1) := by
  have a : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp
    (Matrix.mem_unitaryGroup_iff.mpr (run_unitary (prepare S)))
  have t : (if b then run S.init else 1) * (if b then (run S.init)ᴴ else 1) = 1 := by
    cases b
    · simp
    · exact run_unitary S.init
  calc
    _ = Uᴴ * (E[b] * ((if b then run S.init else 1) * (if b then (run S.init)ᴴ else 1))) := by
      rw [t,Matrix.mul_one]
    _ = _ := by
      rw [prepare] at a ⊢
      rw [← Matrix.mul_assoc E[b],← initialized,← Matrix.mul_assoc,← Matrix.mul_assoc,a,Matrix.one_mul]

theorem restrict (h : Bits w) : K * (Uᴴ * F[h]) = R * (Uᴴ * F[h]) := by
  have on (b : Bool) : K * Uᴴ * E[b] = R * Uᴴ * E[b] := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc R,inverse,← Matrix.mul_assoc,← Matrix.mul_assoc R,exchange_on S.dim]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc R]
  ext i j : 1
  have t := congrFun (congrFun (on (enabled P j)) i) (data (P := P) S.dim S.code h j)
  rw [OwfCommit.NativeResponseSectors.multiply_insert,OwfCommit.NativeResponseSectors.multiply_insert] at t ⊢
  exact t

def circuit : Steps (p+k+w+2) :=
  mark S ++ V19CHVQueryReflection.word (prepare S) (exchange p k w) ++ backward (mark S)

theorem action (h : Bits w) :
    run (circuit S) * insert (port S h) = insert (port S h) * gate P h := by
  simp only [circuit,V19CHVQueryReflection.word,run_append,run_backward (prepare S),
    Matrix.mul_assoc,act,restrict,transported_gate]
  rw [← Matrix.mul_assoc,unmark]

end
end OwfCommit.V19RowProofAction
