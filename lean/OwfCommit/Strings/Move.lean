import OwfCommit.Strings.MoveCore
import OwfCommit.Strings.Packet
import OwfCommit.Strings.Issue
import OwfCommit.Arguments.Implementation.Readback

/-! Generate the padded intermediate call from the public packet.
The observer recovers the measurement address at the original environment
width and writes the new report with the unchanged earlier traffic. -/
namespace OwfCommit.StringCommitment

open StringController (WritesMove)
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmJoin (digits)
open WordAlgorithmSlice (join)
open WordAlgorithmHistory (concat)
open WordAlgorithmSum (numEq)
open WordAlgorithmSub (minus)
open ArgumentImplementationJobs (gateBytes Outcome)
open ArgumentImplementationReadback (basis_fields restore address)
open ArgumentImplementationReserve (padded)
open ArgumentImplementationObserve (reportEncoding)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 2300

theorem write_move {P : BitProtocol} {m : ℕ → ℕ} {A : Sender m} {k : ℕ → ℕ}
    (ok : Public P) (a : Uniform A) (M : Generated m) (K : Generated k) :
    WritesMove (fun y : Middle P A => y.n) (fun y => y.j) (fun y => y.q.t)
      (fun y => y.q.bytes) (move P A k) := by
  let n := fun y : Middle P A => y.n
  let t := fun y : Middle P A => y.q.t
  let c := fun y : Middle P A => y.q.bytes
  let u := gateBytes n t c
  let h := fun y : Middle P A => y.q.history
  let d := fun y : Middle P A => y.q.x.2
  let b := fun y => A.send (n y) (h y) (d y)
  let e := fun y => (b y).env
  have Q := parse ok a M (fun y : Middle P A => y.q) (fun y => y.lt.le)
  have F : Fits n (gateBytes n t c) := Q.fit
  have N : Computes n u (digits n) := Q.security
  have R : Request n u n h d := ⟨F,N,concat F Q.prior Q.trace,Q.control⟩
  have S := a.send R
  have W := a.width.get F N
  refine ⟨padded b F W (K.get F N) S,?_⟩
  have fields := VerifierInputBlock.typed F S
    (b := fun y => (b y).description) (fun _ => GateStream.decode_encode _)
  have E : Computes n u (digits e) :=
    numEq (minus F fields.qubits W) (fun _ => Nat.add_sub_cancel_left _ _)
  obtain ⟨G,U,I⟩ := basis_fields F E
  let s := fun i : Outcome e => i.1
  have R' : Request (n ∘ s) (address u e) (n ∘ s) (h ∘ s) (d ∘ s) :=
    ⟨G,U.seq (N.restrict s),U.seq (R.trace.restrict s),U.seq (R.control.restrict s)⟩
  obtain ⟨D,C⟩ := a.report (fun i : Outcome e => i.2) R' I
  have saved := join G (U.seq (Q.prior.restrict s)) C
  have packed := join G (U.seq (Q.index.restrict s)) saved
  exact (restore F E).seq (reportEncoding G D packed)

end
end OwfCommit.StringCommitment
