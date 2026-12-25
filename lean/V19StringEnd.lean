import V19StringCut
import V19StringLast
import V19StringMark
import V19StringBeginData
import V19StringLoop
import V19StringPacket

/-! Compile the final call on each admitted transcript. The remaining
sessions use the original private state. Each resulting history supplies
the complete public transcript and control for the terminal test. -/
namespace OwfCommit.V19String

open V19RoutineProofCalc (Fits Computes)
open V19RoutineProofGrowth (Poly)
open V19RoutineProofJoin (digits number plus)
open V19RoutineProofMul (times)
open V19RoutineProofSub (minus)
open V19RoutineProofHistory (concat)
open V19RoutineProofSlice (join)
open V19LastProofTicket (Fields Ticket scale key)
open V19BridgeProofCode (Last)
open V19BridgeProofJobs (gateBytes WritesLast)
open V19BridgeProofPad (extend)
open V19StringLast (Reads)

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
  let t := fun i => l i * cost P (n i)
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
  obtain ⟨k,K,z,W,score⟩ := V19StringLast.realize (n := n) (v := v) (c := c)
    (p := p) (e := e) (t := t) S test D valid reads G
  exact ⟨k,K,z,W,fun i ρ b => score i P b ρ⟩

end
end OwfCommit.V19String
