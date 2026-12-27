import OwfCommit.Transcripts.Encoding.Processor

/-!
# Classical resource bounds for the log buffer

One call charges the whole NAND generator clock, all input and output
preparation, and all wires even if the same circuit is reused. Event
fields arrive as bit streams with a unary edge number. Bounded prefix
reads suffice for the specified operation. A complete scan of all fields
is an extra charge, explicitly accounted for on successful transcripts.
-/
namespace OwfCommit.TranscriptBuffer
open TranscriptBridge WordAlgorithmGrowth
open CircuitBoolean.Clock (pad)
set_option maxHeartbeats 320000

/-- A read of a data cell or a blank costs one unit. Each output bit
also costs one. The zero capacity case does not inspect its input. -/
def stage : ℕ → Message → Message × ℕ
  | 0, _ => ([true],1)
  | t+1, [] => (true :: List.replicate (t+1) false,t+3)
  | t+1, b::w =>
    let out := stage t w
    (b :: out.1,out.2+2)

theorem stage_exact (t : ℕ) (w : Message) :
    (stage t w).1 = pad t w ∧ (stage t w).2 ≤ 2*(t+1) := by
  induction t generalizing w with
  | zero => exact ⟨rfl,show 1 ≤ 2 by decide⟩
  | succ t ih =>
    cases w with
    | nil => exact ⟨rfl,show t+3 ≤ 2*(t+1+1) by omega⟩
    | cons b w =>
      obtain ⟨eq,h⟩ := ih w
      exact ⟨congrArg (List.cons b) eq,show (stage t w).2+2 ≤ 2*(t+1+1) by omega⟩

def portCharge (B : ℕ) (f : Fields) :=
  2*(2*B+4) + (stage (B+1) f.tag).2 + (stage (B+1) f.edge).2 +
    (stage (B+1) f.input).2 + (stage (B+1) f.reply).2

theorem port_bound (B : ℕ) (f : Fields) : portCharge B f ≤ 2*arity B := by
  have a := (stage_exact (B+1) f.tag).2
  have b := (stage_exact (B+1) f.edge).2
  have c := (stage_exact (B+1) f.input).2
  have d := (stage_exact (B+1) f.reply).2
  unfold portCharge arity
  omega

/-- A separate complete scan counts all four fields including the
blank test at the end of each. This cost depends on the true lengths. -/
def scanCharge (e : Event) :=
  let f := fields e
  f.tag.length + f.edge.length + f.input.length + f.reply.length + 4

theorem scan_packet (e : Event) : 2 * scanCharge e = (packet e).length + 4 := by
  simp only [scanCharge,packet,Fields.length]
  omega

theorem scan_total (es : List Event) : (es.map scanCharge).sum ≤ (encode es).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [encode_cons,List.length_append,List.map_cons,List.sum_cons]
    have h := scan_packet e
    rw [packet_length] at h ⊢
    omega

/-- A complete scan cannot be charged at a function of the buffer width
alone on arbitrary events. The bounded port still detects the overflow. -/
theorem unbounded_scan (B C : ℕ) :
    ∃ e, C < scanCharge e ∧ portCharge B (fields e) ≤ 2*arity B ∧
      bits (update B e (start B)) = overflow B := by
  let e := Event.deliver (List.replicate (C+B+1) false)
  have len : (packet e).length = 10 + 2*(C+B+1) := by simp [e,packet_length,payload]
  refine ⟨e,?_,port_bound B _,?_⟩
  · have h := scan_packet e
    omega
  · change bits (feed (update B) (start B) [e]) = _
    rw [stored,encode_cons,encode_nil,List.append_nil,stash,ite_eq_left (by omega)]

namespace Processor
variable (H : Processor)

/-- Input and final port scans, complete generator clock, NAND wires,
and two traversals of the circuit's delimited output. -/
def charge (B : ℕ) :=
  let n := arity B
  4*n + H.generator.fuel n + (H.layout n).wireCount + 2*((H.layout n).capacity+1)

theorem charge_bound (B : ℕ) :
    H.charge B ≤ 4 * arity B + 4 * H.generator.fuel (arity B) := by
  let n := arity B
  obtain ⟨z,h,eq⟩ := H.emits n
  obtain ⟨len,spent⟩ := H.generator.run_bounds h
  rw [eq] at len
  have a := (H.layout n).size_le
  have b : (H.layout n).capacity + 1 ≤ (H.layout n).encode.length := by
    rw [CircuitBoolean.Layout.encode,WordAlgorithmPair.pack_len]
    omega
  change 4*n + H.generator.fuel n + (H.layout n).wireCount + 2*((H.layout n).capacity+1)
    ≤ 4*n + 4*H.generator.fuel n
  omega

theorem charge_poly : Poly id H.charge := by
  have n : Poly id arity := ((const id 6).mul (self id)).add (const id 12)
  exact (((const id 4).mul n).add ((const id 4).mul (n.fuel H.generator))).mono H.charge_bound

/-- One call per event, B indexed reads, one overflow probe,
initialization of the B+2 state bits, and an optional full input scan. -/
def total (B : ℕ) (es : List Event) :=
  (es.length+B+1)*H.charge B + (B+2) + (es.map scanCharge).sum

/-- At capacity `B`, a fitting transcript has at most `B` events. Allow
that many writes, `B` indexed reads, one overflow probe, initialization
of `B + 2` bits and up to `B` units for a complete input scan. -/
def budget (B : ℕ) := (B+B+1)*H.charge B + (B+2) + B

/-- The encoded length bounds both the number of event writes and the
cost of scanning their fields in full. -/
theorem total_le {B : ℕ} {es : List Event} (fit : (encode es).length ≤ B) :
    H.total B es ≤ H.budget B := by
  have n := (count_le es).trans fit
  exact Nat.add_le_add (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (by omega : es.length+B+1 ≤ B+B+1)) _)
    ((scan_total es).trans fit)

theorem budget_poly : Poly id H.budget := by
  have b := self (id : ℕ → ℕ)
  exact ((((b.add b).add (const id 1)).mul H.charge_poly).add (b.add (const id 2))).add b

/-- A polynomially bounded *supplied* capacity suffices for the running
cost of the buffer. Computing the capacity itself is a separate task. -/
theorem poly_on_bound {X : Type} {r B : X → ℕ} {es : X → List Event}
    (width : Poly r B) (fit : ∀ x, (encode (es x)).length ≤ B x) :
    Poly r (fun x => H.total (B x) (es x)) :=
  (H.budget_poly.compose (a := B) width).mono fun x => H.total_le (fit x)

end Processor
end OwfCommit.TranscriptBuffer
