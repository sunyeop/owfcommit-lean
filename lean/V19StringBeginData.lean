import V19StringIssue
import V19StringBeginValid
import V19BridgeProofObserve
import V19ResponderProofSelect

/-! Uniform clocks, fair index decoding and the first measured report. -/
namespace OwfCommit.V19String

open V19StackProofCode (Word)
open V19RoutineProofCalc (Fits Computes)
open V19RoutineProofJoin (digits plus number)
open V19RoutineProofMul (times)
open V19RoutineProofRelease (literal)
open V19RoutineProofSlice (joinWords)
open V19BootProofTape (Tape)
open V19BootProofScript (Script History)
open V19BootProofRepeat (Info)
open V19BootProofLaunch (write)
open V19FiniteGateSet (basis)
open V19GateStream (unary)
open V19BridgeProofJobs (unary_room)
open scoped Classical

noncomputable section
set_option maxHeartbeats 1050000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false

variable {P : BitProtocol} {m : ℕ → ℕ} {A : Sender m}

theorem space_code (ok : Public P) (a : Uniform A) (M : Generated m) :
    Generated (space P A) := by
  have F : Fits id unary := unary_room id
  exact plus F (plus F a.cap ok.coins) (bits_code M)

theorem cost_code (ok : Public P) : Generated (cost P) := by
  have F : Fits id unary := unary_room id
  exact plus F (number F 1) ok.rounds

theorem ticks_code (ok : Public P) (M : Generated m) : Generated (fun n => ticks P n m) := by
  have F : Fits id unary := unary_room id
  have one := number F 1
  exact plus F one (plus F (times F M (cost_code ok)) one)

variable {X : Type} {r n j : X → ℕ} {u : X → Word} {x : X → Row}
    {h : ∀ i, History (space P A (n i))}

theorem begin_index {v : ∀ i, Bits (bits (m (n i)))}
    (M : Generated m) (F : Fits r u) (N : Computes r u (digits n))
    (V : Computes r u (fun i => List.ofFn (v i))) :
    Computes r u (digits fun i => (basis _ (v i)).val) := by
  have cap := plus F (M.get F N) (number F 1)
  have value := V19ResponderProofSelect.rank (m := fun i => m (n i)+1) (t := v) F cap V
  exact value.output fun i => by simp only [digits,bits,basis,V19NPFastBinary.binary_eq]

private theorem begin_fields {v w : X → Word} (F : Fits r u)
    (V : Computes r u (fun i => joinWords (v i) (w i))) :
    Computes r u v ∧ Computes r u w := by
  obtain ⟨L,R⟩ := V19RoutineProofSlice.split (u := v) (v := w)
    (V19RoutineProofFlush.fits_of_computes V F)
  exact ⟨V.seq L,V.seq R⟩

theorem emit_info (a : Uniform A) (F : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits j)) (V : Computes r u (fun i => save (x i))) (H : Tape r u h) :
    Info r u (fun _ => write) (fun i => emit P A (n i) (j i) (x i)) h := by
  obtain ⟨T,C⟩ := begin_fields (v := fun i => V19RoutineProofTrace.record (x i).1)
    (w := fun i => (x i).2) F V
  have Q : Request r u n (fun i => (x i).1) (fun i => (x i).2) := ⟨F,N,T,C⟩
  have U := issue_info (P := P) a Q H
  let y := fun i => (issue P A (n i) (x i).1 (x i).2).value (h i)
  obtain ⟨D,E⟩ := begin_fields (v := fun i => (y i).1) (w := fun i => (y i).2) F U.value
  have result := V19RoutineProofSlice.join F J (V19RoutineProofSlice.join F T E)
  exact ⟨U.gates,V19BridgeProofObserve.reportEncoding F D result⟩

end
end OwfCommit.V19String
