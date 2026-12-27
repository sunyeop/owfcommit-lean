import OwfCommit.Strings.Cut
import OwfCommit.Strings.Last
import OwfCommit.Strings.Mark
import OwfCommit.Strings.BeginData
import OwfCommit.Strings.Loop
import OwfCommit.Strings.Packet

/-! Compile the final call on each admitted transcript. The remaining
sessions use the original private state. Each resulting history supplies
the complete public transcript and control for the terminal test. -/
namespace OwfCommit.StringCommitment

open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmGrowth (Poly)
open WordAlgorithmJoin (digits number plus)
open WordAlgorithmMul (times)
open WordAlgorithmSub (minus)
open WordAlgorithmHistory (concat)
open WordAlgorithmSlice (join)
open TerminalCircuitTicket (Fields Ticket scale key)
open ArgumentImplementationCode (Last)
open ArgumentImplementationJobs (gateBytes WritesLast)
open ArgumentImplementationPad (extend)
open StringLast (Reads)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2600

variable {P : BitProtocol} {m : ℕ → ℕ} {A : Sender m}

theorem write_end (ok : Public P) (a : Uniform A) (M : Generated m) :
    ∃ k : ℕ → ℕ, Generated k ∧
      ∃ z : ∀ i : End P A, Last (A.width i.n + k i.n),
        WritesLast (fun i : End P A => i.n) (fun i => i.q.t) (fun i => i.q.bytes) z ∧
        ∀ (i : End P A) (ρ : Memory A i.n) b,
          OpeningMixture.score ((z i).test i.q.t (extend (A.width i.n) (k i.n) ρ)) P i.n b =
            after P A i.n i.q ρ b := by
  let n := fun i : End P A => i.n
  let v := fun i : End P A => i.q.t
  let c := fun i : End P A => i.q.bytes
  let u := gateBytes n v c
  let p := fun i => A.width (n i)
  let e := fun i => space P A (n i)
  let l := fun i : End P A => remaining (m := m) i.n i.q.i.val
  let t := fun i => l i * sessionSteps P (n i)
  let x := fun i : End P A => (i.q.history,i.q.x.2)
  let S := fun i : End P A => rest P A i.n i.q.i.val i.q.x i.q.t
  let test := fun (i : End P A) (y : Row) => arm P A i.n y i.q.i
  have Q := parse ok a M (fun i : End P A => i.q) (fun _ => le_rfl)
  have F : Fits n u := Q.fit
  have N : Computes n u (digits n) := Q.security
  have I : Computes n u (digits fun i => i.q.i.val) := Q.index
  have L : Computes n u (digits l) := minus F (M.get F N) (plus F I (number F 1))
  have V : Computes n u (fun i => save (x i)) :=
    join F (concat F Q.prior Q.trace) Q.control
  have D : Fields n u p e t :=
    ⟨F,Q.present,N,a.width.get F N,(space_code ok a M).get F N,
      times F L ((cost_code ok).get F N)⟩
  have valid : ∀ i, (S i).Valid := fun i => many_valid (P := P) a (n i) (x i) (l i)
  have reads : Reads S n u := by
    intro Y s r w h fit poly src tape
    exact (many_info ok a (x := x ∘ s) fit
      (src.seq ((N.restrict s).raise poly)) (src.seq ((L.restrict s).raise poly))
      (src.seq ((V.restrict s).raise poly)) tape).gates
  obtain ⟨src,_,tape⟩ := D.split
  let y := fun z : Ticket e t => (S z.i).value z.h.val
  have N' := src.seq (N.restrict Ticket.i)
  have replay := many_info ok a (x := fun z : Ticket e t => x z.i) D.fit N'
    (src.seq (L.restrict Ticket.i)) (src.seq (V.restrict Ticket.i)) tape
  obtain ⟨history,control⟩ := unsave (x := y) D.fit replay.value
  have request : Request (scale n) (key u) (fun z : Ticket e t => n z.i)
      (fun z => (y z).1) (fun z => (y z).2) := ⟨D.fit,N',history,control⟩
  have G := arm_generated ok a M y (fun z => z.i.q.i) request (src.seq (I.restrict Ticket.i))
  obtain ⟨k,K,z,W,score⟩ := StringLast.realize (n := n) (v := v) (c := c)
    (p := p) (e := e) (t := t) S test D valid reads G
  exact ⟨k,K,z,W,fun i ρ b => score i P b ρ⟩

end
end OwfCommit.StringCommitment
