import OwfCommit.Strings.External.TailInfo
import OwfCommit.Strings.Last
import OwfCommit.Strings.Packet

/-! Compile an outcome-dependent opening test after the last call. The
length field is recovered from the same script output as the transcript
and the control, so the test is generated for precisely that branch. -/
namespace OwfCommit.LengthTail

open StringCommitment (Sender Row Public Uniform Generated Request Memory End space
  space_code save unsave parse)
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmJoin (digits)
open WordAlgorithmHistory (concat)
open WordAlgorithmSlice (join)
open TerminalCircuitTicket (Fields Ticket scale key)
open TerminalCircuitArm (Arm)
open ArgumentImplementationCode (Last)
open ArgumentImplementationJobs (gateBytes WritesLast)
open ArgumentImplementationPad (extend)
open StringLast (Reads)
open NPStreamGraphScore (scoreMean)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000

variable {P : BitProtocol} {U : ℕ → ℕ} {A : Sender U}

theorem write_end (ok : Public P) (a : Uniform A) (M : Generated U)
    (arm : ∀ n (i : Fin (U n)), Length (U n) i.val → Row → Arm (A.width n))
    (G : ∀ {X : Type} {r n : X → ℕ} {u : X → Message} (x : X → Row)
      (i : ∀ z, Fin (U (n z))) (l : ∀ z, Length (U (n z)) (i z).val),
      Request r u n (fun z => (x z).1) (fun z => (x z).2) →
      Computes r u (digits fun z => (i z).val) →
      Computes r u (digits fun z => (l z).val) →
      TerminalCircuitUniform.Generated (p := fun z => A.width (n z)) r u
        (fun z => arm (n z) (i z) (l z) (x z))) :
    ∃ k : ℕ → ℕ, Generated k ∧
      ∃ z : ∀ i : End P A, Last (A.width i.n + k i.n),
        WritesLast (fun i : End P A => i.n) (fun i => i.q.t) (fun i => i.q.bytes) z ∧
        ∀ (i : End P A) (ρ : Memory A i.n) b,
          OpeningMixture.score ((z i).test i.q.t (extend (A.width i.n) (k i.n) ρ)) P i.n b =
            scoreMean ((tail P A i.n i.q.i (i.q.history,i.q.x.2)).run (ticks P U i.n) ρ)
              (fun y => (arm i.n i.q.i y.1.1 y.1.2).score P i.n i.q.t b y.2.density) := by
  let n := fun i : End P A => i.n
  let v := fun i : End P A => i.q.t
  let c := fun i : End P A => i.q.bytes
  let u := gateBytes n v c
  let p := fun i => A.width (n i)
  let e := fun i => space P A (n i)
  let t := fun i => ticks P U (n i)
  let x := fun i : End P A => (i.q.history,i.q.x.2)
  let S := fun i : End P A => tail P A i.n i.q.i (x i)
  let test := fun (i : End P A) (y : Length (U i.n) i.q.i.val × Row) =>
    arm i.n i.q.i y.1 y.2
  have Q := parse ok a M (fun i : End P A => i.q) (fun _ => le_rfl)
  have F : Fits n u := Q.fit
  have N : Computes n u (digits n) := Q.security
  have I : Computes n u (digits fun i => i.q.i.val) := Q.index
  have V : Computes n u (fun i => save (x i)) :=
    join F (concat F Q.prior Q.trace) Q.control
  have D : Fields n u p e t :=
    ⟨F,Q.present,N,a.width.get F N,(space_code ok a M).get F N,(ticks_code ok M).get F N⟩
  have valid : ∀ i, (S i).Valid := fun i => tail_valid (P := P) a i.n i.q.i (x i)
  have reads : Reads S n u := by
    intro Y s r w h fit poly src tape
    exact (tail_info ok a M (i := fun z => (s z).q.i) (x := x ∘ s) fit
      (src.seq ((N.restrict s).raise poly)) (src.seq ((I.restrict s).raise poly))
      (src.seq ((V.restrict s).raise poly)) tape).gates
  obtain ⟨src,_,tape⟩ := D.split
  let y := fun z : Ticket e t => (S z.i).value z.h.val
  have N' := src.seq (N.restrict Ticket.i)
  have I' := src.seq (I.restrict Ticket.i)
  have replay := tail_info ok a M (i := fun z : Ticket e t => z.i.q.i)
    (x := fun z : Ticket e t => x z.i) D.fit N' I' (src.seq (V.restrict Ticket.i)) tape
  obtain ⟨L,Y⟩ := unpack (y := y) D.fit replay.value
  obtain ⟨history,control⟩ := unsave (x := fun z => (y z).2) D.fit Y
  have request : Request (scale n) (key u) (fun z : Ticket e t => n z.i)
      (fun z => (y z).2.1) (fun z => (y z).2.2) := ⟨D.fit,N',history,control⟩
  have H := G (fun z => (y z).2) (fun z => z.i.q.i) (fun z => (y z).1) request I' L
  obtain ⟨k,K,z,W,score⟩ := StringLast.realize (n := n) (v := v) (c := c)
    (p := p) (e := e) (t := t) S test D valid reads H
  exact ⟨k,K,z,W,fun i ρ b => score i P b ρ⟩

end
end OwfCommit.LengthTail
