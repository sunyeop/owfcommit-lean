import OwfCommit.Simulation.QueryCompiler.History

/-! Storage bounds for the verifier history, with separate length bounds
for sender messages and observer replies. -/
namespace OwfCommit.VerifierQuerySize

open VerifierQueryHistory (encode stopped traces)
open WordAlgorithmTrace (record body)
open WordAlgorithmSequence (serial cost total serial_size total_ofFn)
open WordAlgorithmGather (size_record)
open HamiltonianProtocol MatrixGuess
open AdaptiveVerifierProgram (History)
open WordAlgorithmGrowth
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def traceLimit (U B L : ℕ) := L*(2*U+2*B+3)+1

def limit (h U B L : ℕ) :=
  2*(entries h*(2*traceLimit U B L+2)+1)+1+(2*entries h+2*U+3)

variable {h U B L : ℕ}

theorem traceBound (t : Transcript) (length : t.length ≤ L)
    (traffic : ∀ p, p ∈ t → p.1.length ≤ U ∧ p.2.length ≤ B) :
    (record t).length ≤ traceLimit U B L := by
  apply le_trans (b := traceLimit U B t.length) _ (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ length) _)
  clear length
  induction t with
  | nil => simp [size_record,traceLimit,WordAlgorithmTrace.body_nil]
  | cons p t ih =>
    have ⟨A,D⟩ := traffic p (List.mem_cons_self ..)
    have E := ih (fun q hq => traffic q (List.mem_cons_of_mem _ hq))
    rw [size_record,traceLimit] at E
    rw [size_record,traceLimit,List.length_cons,Nat.succ_mul,WordAlgorithmTrace.body_cons,
      List.length_append,List.length_append,GraphWire.frame_length,GraphWire.frame_length]
    omega

open private OwfCommit.AdaptiveVerifierQuery.Query.encodeStopped from OwfCommit.Circuits.AdaptiveControl.AdaptiveVerifierQuery

theorem stopBound (hist : History h)
    (failure : ∀ i m, hist.stopped = some (i,m) → i < entries h ∧ m.length ≤ U) :
    (stopped hist.stopped).length ≤ 2*entries h+2*U+3 := by
  rcases eq : hist.stopped with _|⟨i,m⟩
  · change 1 ≤ _
    omega
  · obtain ⟨hi,hm⟩ := failure i m eq
    have log : Nat.clog 2 (i+1) ≤ i+1 :=
      (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (Nat.lt_pow_self Nat.one_lt_two).le
    simp only [stopped,OwfCommit.AdaptiveVerifierQuery.Query.encodeStopped,
      List.length_cons,List.length_append,NPRowCodec.encodeNat_length,GraphWire.frame_length]
    omega

theorem bound (hist : History h) (length : ∀ e, (hist.commitments e).length ≤ L)
    (traffic : ∀ e p, p ∈ hist.commitments e → p.1.length ≤ U ∧ p.2.length ≤ B)
    (failure : ∀ i m, hist.stopped = some (i,m) → i < entries h ∧ m.length ≤ U) :
    (encode hist).length ≤ limit h U B L := by
  rw [encode,List.length_append,GraphWire.frame_length,serial_size,limit]
  refine Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.add_le_add_right ?_ _)) _) (stopBound hist failure)
  rw [traces,total_ofFn]
  calc
    _ ≤ ∑ _ : Fin (entries h), (2*traceLimit U B L+2) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (traceBound _ (length _) (traffic _))) _
    _ = _ := by simp

theorem tracePoly {X : Type} {r U B L : X → ℕ} (a : Poly r U) (b : Poly r B)
    (c : Poly r L) : Poly r (fun x => traceLimit (U x) (B x) (L x)) :=
  (c.mul ((((const r 2).mul a).add ((const r 2).mul b)).add (const r 3))).add (const r 1)

theorem poly {X : Type} {r h U B L : X → ℕ} (d : Poly r (fun x => entries (h x)))
    (a : Poly r U) (b : Poly r B) (c : Poly r L) :
    Poly r (fun x => limit (h x) (U x) (B x) (L x)) := by
  have t := tracePoly a b c
  have s := (d.mul (((const r 2).mul t).add (const r 2))).add (const r 1)
  exact (((const r 2).mul s).add (const r 1)).add
    ((((const r 2).mul d).add ((const r 2).mul a)).add (const r 3))

end OwfCommit.VerifierQuerySize
