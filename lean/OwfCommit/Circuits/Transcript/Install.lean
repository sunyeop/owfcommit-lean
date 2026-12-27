import OwfCommit.Circuits.Transcript.Generate
import OwfCommit.Circuits.Transcript.ActionWire

/-!
# Installation of a transcript writer

One and the same TM0-generated device serves all rounds, graph sizes,
private widths, reports and reference systems. The permitted packet
bound is imposed on the original request. The new device obtains no
round-dependent advice.
-/
namespace OwfCommit.TranscriptCircuit

open FrontierCircuit (Device)
open CircuitModel (Network)
open CircuitDefer (Compiled action compile_uniform)
open AdaptiveVerifier (Family transport transport_equiv)
open CircuitContinuation (Equivalent deferred)
open SharedOpeningProgram (Hardware)
open SharedOpening (decodeReport)
open TranscriptBridge.Terminal (Writer)
open CircuitOracle (addBits)
open AdaptiveVerifierProgram (request)
open GuessCircuitCost (Round)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 770000
set_option maxRecDepth 2600

namespace Request

variable {c k : ℕ} {A : Family} {W : Writer} {M : Hardware}

abbrev Implements (c k : ℕ) (A : Family) (W : Writer) (M : Hardware) :=
  Compiled (size (c := c) (k := k)) bytes (logged A W) (valid A W) (respond A) M

theorem compile (c k : ℕ) (A : Family) (W : Writer) :
    ∃ M, Implements c k A W M :=
  compile_uniform (uniform A W c k) (fits c k) (valid A W) (observer A c k)

def device (M : Hardware) := Device.ofNetwork (Network.ofHardware M)

theorem dim (x : Request c k) : 2^(Nat.clog 2 x.q.round.d + x.bits) = x.q.round.d * 2^x.bits := by
  rw [pow_add,x.dimension]

theorem implementation (H : Implements c k A W M) (x : Request c k) :
    Equivalent
      (transport x.dim (action (logged A W x) (valid A W x) (decodeReport ∘ respond A x)))
      ((device M).denote.act x.size (x.q.round.d * 2^x.bits) x.bytes) := by
  rw [device,Device.hardware]
  exact transport_equiv x.dim _ _ _ _
    (deferred (logged A W x) (valid A W x) _ _ _ (respond A x) (H.stack.load x) (H.stack.read x))

theorem attaches (H : Implements c k A W M) (x : Request c k) :
    Attaches (A.target.denote.act x.q.round.size x.q.round.d x.q.encode)
      ((device M).denote.act x.size (x.q.round.d * 2^x.bits) x.bytes)
      (addBits (terminalMask W x.room x.q)) := by
  intro r a ρ K z
  exact Attaches.right (Attaches.left
    (action_log_dim x.bits (call A x.q).body (terminalMask W x.room x.q)
      (call A x.q).ok (decodeReport ∘ (call A x.q).answer) x.dimension x.dim)
    (call_run A x.q x.dimension)) (implementation H x) a ρ K z

theorem records (H : Implements c k A W M) (J : Round) (d : 2^Nat.clog 2 J.d = J.d) :
    Records A.target (device M) J (bankWidth c k J.n J.size)
      (fun z => addBits (mask W (capacity c k J.size) J.n J.i z)) (capacity c k J.size) := by
  intro hist ph len
  let x : Request c k := ⟨request J hist ph,d,len⟩
  intro r a ρ K z
  refine Attaches.congr (attaches H x) ?_ a ρ K z
  cases ph <;> first | rfl | exact blank_update _

end Request

theorem install (A : Family) (W : Writer) (c k : ℕ) :
    ∃ E : Device, ∀ J : Round, 2^Nat.clog 2 J.d = J.d →
      Records A.target E J (bankWidth c k J.n J.size)
        (fun z => addBits (mask W (capacity c k J.size) J.n J.i z)) (capacity c k J.size) := by
  obtain ⟨M,h⟩ := Request.compile c k A W
  exact ⟨Request.device M, Request.records h⟩

end
end OwfCommit.TranscriptCircuit
