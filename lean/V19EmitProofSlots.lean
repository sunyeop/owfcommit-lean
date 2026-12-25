import V19EmitProofOutcome
import V19EmitProofReform
import V19PivotProof

/-! Decode the actual measured pivot trace. The public challenge and
the two environment records precede all reversible work registers.
No validity test on the supplied Kraus path is required. -/
namespace OwfCommit.V19EmitProofSlots

open ClassicalInteraction NativeSenderOpening
open V19UniformSender (Program)
open V19PivotProofView (Fields header cap)
open V19PivotProofPlan (registered config history unpack)
open V19CHVWireOracle (Coordinate)
open V19CHVFullSpaceNode (Workspace liveControl)
open V19CoherentProofShape (bits zeroes traceWord workspace work clock of_bits clock_length)
open V19EmitProofReform (list_append)
open V19EmitProofOutcome (Point)
open V19UniformWordMachine (Machine)
open V19ScheduleProofPlan (bytes)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2400

def sample (n : ℕ) (v : Message) : Bits n :=
  bits n ((v ++ zeroes n).take n)

theorem sample_eq (n : ℕ) (v : Message) :
    List.ofFn (sample n v) = (v ++ zeroes n).take n := by
  apply of_bits
  simp

theorem sample_head {n : ℕ} (h : Bits n) (v : Message) :
    sample n (List.ofFn h ++ v) = h := by
  apply List.ofFn_injective
  rw [sample_eq,List.append_assoc,List.take_left' List.length_ofFn]

def skip (l : ℕ) (v : Message) := ((v.drop 1).drop l).drop 3

def challenge (n : ℕ) (v : Message) := sample n v
def first (w n : ℕ) (v : Message) := sample n (v.drop w)
def second (w n : ℕ) (v : Message) := sample n ((v.drop w).drop n)

variable (P : BitProtocol) (A : Program) (live : Transcript → Bool) (z : Fields)

local notation "C" => V19UniformSender.interpreter.circuit P A z.n
local notation "R" => registered P A z.n
local notation "B" => V19PivotProofView.setup A z
local notation "k" => cap A z
local notation "j" => z.offset+2*z.pos
local notation "row" => InteractiveHashing.encodeRow (n := z.w) z.pos
local notation "q" => (z.t,z.ctrl)
local notation "P₀" => V19CHVCoherentRow.rowProgram C live z.offset z.pos z.w q
local notation "p" => V19PivotProofView.mem A z

def decode {m : ℕ} (h : Bits z.w) (a : Bits m) : Option Point :=
  let y := skip (header A z).length (List.ofFn a)
  if a ≠ (fun _ => false) ∧ challenge z.w y = h then
    V19EmitProofOutcome.read P A z.n live j z.t z.ctrl (row h) (first z.w k y) (second z.w k y)
  else none

variable (M : Machine)
local notation "addr" => V19PivotProofNative.address R live z.offset z.pos z.w q p (header A z) M

theorem trace_fields (h : Bits z.w) (a : ((P₀) h).Path)
    (i : Fin (((P₀) h).instrument.rank a)) :
    ∃ (u v : Bits k) (tail : Message), unpack R live j q (row h) u v = a ∧
      skip (header A z).length (List.ofFn (addr (some ⟨h,a,i⟩))) =
        List.ofFn h ++ (List.ofFn u ++ (List.ofFn v ++ tail)) := by
  let g := history R live j q (row h) a
  obtain ⟨u,v,hg,recovers⟩ : ∃ (u v : Bits k), g = [u,v] ∧
      unpack R live j q (row h) u v = a :=
    ⟨_,_,rfl,V19PivotProofPlan.read_path R live j q (row h) a⟩
  suffices e : ∃ tail, skip (header A z).length (List.ofFn (addr (some ⟨h,a,i⟩))) =
      List.ofFn h ++ (List.ofFn u ++ (List.ofFn v ++ tail)) by
    obtain ⟨t,e⟩ := e
    exact ⟨u,v,t,recovers,e⟩
  rw [V19PivotProofNative.address,V19PivotProofWire.field,V19PivotProofWire.pack,
    list_append,list_append,V19PivotProofNative.trace]
  let b := (V19PivotProofPlan.plan R live z.offset z.pos z.w q h).accept g
  have len : (traceWord B M b h 2 g (V19CoherentProofReport.answer B b)).length = workspace B M :=
    V19CoherentProofShape.trace_length B M _ (by exact le_rfl) _ (by exact le_rfl) _
  erw [of_bits len]
  unfold traceWord V19CoherentProofShape.input
  have time : (clock B 2).length = 3 := clock_length B (by exact le_rfl)
  change ∃ t, skip (B).header.length _ = List.ofFn h ++ (List.ofFn u ++ (List.ofFn v ++ t))
  simp only [List.append_assoc,List.cons_append,skip,List.drop_succ_cons,List.drop_zero,
    List.drop_left,List.drop_left' time,hg,bytes,List.flatMap_cons,List.flatMap_nil,
    List.nil_append]
  exact ⟨_,rfl⟩

theorem correct (h : Bits z.w) (s : Workspace P₀) :
    decode P A live z h (addr s) = liveControl P₀ h s := by
  rcases s with _ | ⟨g,a,i⟩
  · simp [decode,V19PivotProofNative.address,liveControl]
  obtain ⟨u,v,t,recover,eq⟩ := trace_fields P A live z M g a i
  have nz : addr (some ⟨g,a,i⟩) ≠ (fun _ => false) := by
    intro off
    have hb : addr (some ⟨g,a,i⟩) = addr none := off
    exact Option.some_ne_none _
      (V19PivotProofNative.address_injective R live z.offset z.pos z.w q p (header A z) M hb)
  dsimp only [decode]
  rw [eq,challenge,sample_head,first,second,List.drop_left' List.length_ofFn,
    List.drop_left' List.length_ofFn,sample_head,sample_head]
  by_cases same : g = h
  · subst g
    rw [ite_eq_left ⟨nz,rfl⟩,V19CHVFullSpaceNode.liveControl_current,
      ← V19EmitProofOutcome.unpack_eq P A z.n live z.t z.ctrl z.offset z.pos z.w h u v]
    rw [recover]
  · rw [ite_eq_right (fun he => same he.2),V19CHVFullSpaceNode.liveControl_foreign P₀ h g same]

theorem growth {m : ℕ} (h : Bits z.w) (a : Bits m) (x : Point)
    (eq : decode P A live z h a = some x) :
    (V19TailProofCode.point x).length ≤ (V19TailProofCode.point q).length +
      (4*(z.pos+1+z.w) + 16 + (V19UniformSender.observer A).fuel z.n) := by
  dsimp only [decode] at eq
  split at eq
  · have size : (row h).length = z.pos+1+z.w := by
      simp [InteractiveHashing.encodeRow]
      omega
    rw [← size]
    exact V19EmitProofOutcome.growth P A z.n live j z.t z.ctrl (row h) _ _ x eq
  · contradiction

end
end OwfCommit.V19EmitProofSlots
