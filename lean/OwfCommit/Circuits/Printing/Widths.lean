import OwfCommit.Circuits.Printing.Box
import OwfCommit.Protocol.Construction.Endpoint
import OwfCommit.Trees.HonestReplyWidth

/-!
# Polynomial bounds for replies and observer outputs

The receiver bound covers arbitrary transcripts and incoming words.
The two box routines have a single common bound, even when the incoming
query exceeds the input window or the measured suffix has zero weight.
-/
namespace OwfCommit.PrintedCircuit.Static.Window

open ProtocolConstructionEndpoint (protocol)
open LengthNormalization (Secure normalized)
open TargetReductionEndpoint (publicIndex code)
open WordAlgorithmGrowth (Poly)
open WordAlgorithmCalc (Fits)
open WordAlgorithmFlush (fits_of_computes)
open AdaptiveSender (fits)
open CircuitDefer (Queries)
open UniformTuringMachine (Polynomial)
open CircuitFeedforward (poly_iff)
open SharedOpening (decodeReport decodeReport_length)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000
set_option maxRecDepth 3100

def Responses (P : BitProtocol) (U : ℕ → ℕ) : Prop :=
  ∀ n r t m, (P.reply n r t m).length ≤ U n

theorem responses {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f) :
    ∃ U, Poly id U ∧ Responses (protocol hf) U := by
  obtain ⟨key,hash,_⟩ := HonestImplementationWidth.hash_sizes (code hf)
  exact ⟨HonestReplyWidth.bound (publicIndex hf).wire (normalized hf).width,
    HonestReplyWidth.polynomial_index (publicIndex hf) key hash (normalized hf).secure.outputLength,
    HonestReplyWidth.reply_length (publicIndex hf).wire (normalized hf).g⟩

structure SizeBound {q : ℕ → ℕ} (B : Box q) (U : ℕ → ℕ) : Prop where
  first : ∀ n w, (B.first n w).length ≤ U n
  out : ∀ (x : B.Domain) (h : Bits (B.extra x)), (B.out x h).length ≤ U x.n
  report : ∀ x h m a, decodeReport (B.out x h) = some (m,a) →
    m.length ≤ U x.n ∧ a.length ≤ U x.n

/-- The decoded message and the next control word also fit together. -/
theorem SizeBound.report_sum {q U : ℕ → ℕ} {B : Box q} (bound : SizeBound B U)
    (x : B.Domain) (h : Bits (B.extra x)) {m a : Message}
    (ok : decodeReport (B.out x h) = some (m,a)) :
    m.length + a.length ≤ U x.n :=
  (decodeReport_length ok).trans (bound.out x h)

private theorem output_bound {X : Type} {r : X → ℕ} {u v : X → Message}
    (I : Fits r u) (T : Polynomial r u v) :
    ∃ U, Poly id U ∧ ∀ x, (v x).length ≤ U (r x) := by
  obtain ⟨c,k,h⟩ := fits_of_computes ((poly_iff I).mp T) I
  exact ⟨fun n => c * (n+1)^k,⟨c,k,fun _ => le_rfl⟩,h⟩

theorem Box.width_bound {q : ℕ → ℕ} (B : Box q) :
    ∃ U, Poly id U ∧ SizeBound B U := by
  obtain ⟨L,p,left⟩ := output_bound (fits B.coefficient B.degree) B.classical
  have I := word_fits B.coefficient B.degree
  have H := appended_fit I (WordAlgorithmJoin.size I B.extra_code)
  obtain ⟨R,r,right⟩ := output_bound H B.reader
  have bound (x : B.Domain) (h : Bits (B.extra x)) :
      (B.out x h).length ≤ L x.n + R x.n :=
    (right (⟨x,h⟩ : Queries B.extra)).trans (Nat.le_add_left ..)
  refine ⟨_,p.add r,?_,bound,?_⟩
  · intro n w
    exact (left (B.clip n w)).trans (Nat.le_add_right ..)
  · intro x h m a ok
    have total := (decodeReport_length ok).trans (bound x h)
    exact ⟨(Nat.le_add_right ..).trans total,(Nat.le_add_left ..).trans total⟩

end
end OwfCommit.PrintedCircuit.Static.Window
