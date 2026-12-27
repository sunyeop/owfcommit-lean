import OwfCommit.Extraction.PivotCircuit.Response
import OwfCommit.Extraction.HonestSuffix.Code

/-! The classical result of a pivot, as recovered from its measured
trace. The length bound holds even for an arbitrary supplied trace. -/
namespace OwfCommit.RowSynthesisOutcome

open ClassicalInteraction NativeSenderOpening
open SenderMachine (Program)
open CHVWireOracle CHVPivotColumnsNative PivotCircuitPlan
open PivotCircuitResponse (Report Mid msg ctrl extend proceed route obs)
open HonestSuffixCode (point)
open WordAlgorithmTrace (record item body body_append)
open WordAlgorithmPair (pack_len)
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2300

open private OwfCommit.CHVWireOracle.bitReport from OwfCommit.Extraction.CHV.WireOracle

abbrev Point := Transcript × Message
def liveReply (live : Transcript → Bool) (t : Transcript) (p : Report) :=
  (p.isSome && decide ((msg p).length = 1)) && live (extend t [] p)

def answer (live : Transcript → Bool) (t : Transcript) (w : Message) (o p : Report) : Option Point :=
  if proceed live t w o && liveReply live (extend t w o) p then
    some (extend (extend t w o) [] p,ctrl p)
  else none

variable (P : BitProtocol) (A : Program) (n : ℕ) (live : Transcript → Bool)
  (j : ℕ) (t : Transcript) (c w : Message)

local notation "C" => SenderMachine.interpreter.circuit P A n
local notation "R" => registered P A n
local notation "k" => A.gates.fuel n

def second (o : Report) (v : Bits k) :=
  obs P A n (j+1) (extend t w o) (ctrl o) v

def read (u v : Bits k) :=
  let o := obs P A n j t c u
  answer live t w o (second P A n j t w o v)

def last (r : Mid) (v : Bits k) : Option Point :=
  (OwfCommit.CHVWireOracle.bitReport C
    ((next C live j r).report (lastRead R live j r v))).map Prod.snd

theorem live_point (m : Message) (v : Bits k) :
    last P A n live j (some (m,t,c)) v =
      let p := obs P A n (j+1) t c v
      if liveReply live t p then some (extend t [] p,ctrl p) else none := by
  change (OwfCommit.CHVWireOracle.bitReport C
    ((obs P A n (j+1) t c v).bind (fun (a,b) =>
      if (a.length == 1) && live (t ++ [(a,[])]) then some (a,t ++ [(a,[])],b)
      else none))).map Prod.snd = _
  rcases obs P A n (j+1) t c v with _ | ⟨a,b⟩
  · rfl
  cases a with
  | nil => rfl
  | cons e d =>
    cases d with
    | nil => cases h : live (t ++ [([e],[])]) <;>
        simp [liveReply,extend,msg,ctrl,h,OwfCommit.CHVWireOracle.bitReport]
    | cons a tail => simp [liveReply,msg,OwfCommit.CHVWireOracle.bitReport]

theorem last_eq (o : Report) (v : Bits k) :
    last P A n live j (route live t w o) v =
      answer live t w o (second P A n j t w o v) := by
  rw [route,answer]
  cases eq : proceed live t w o with
  | false => rfl
  | true => exact RowSynthesisOutcome.live_point P A n live j _ _ _ _

theorem unpack_eq (offset pos width : ℕ) (h : Bits width) (u v : Bits k) :
    let row := InteractiveHashing.encodeRow pos h
    let z := unpack R live (offset+2*pos) (t,c) row u v
    (((CHVCoherentRow.rowProgram C live offset pos width (t,c) h).report z).map Prod.snd) =
      read P A n live (offset+2*pos) t c row u v := by
  change last P A n live (offset+2*pos)
    ((prompt C live (offset+2*pos) (t,c) (InteractiveHashing.encodeRow pos h)).report
      ((R).decode (offset+2*pos) t c u)) v = _
  rw [PivotCircuitResponse.first,last_eq]
  rfl

private theorem increment (a d e : Message) :
    (point (t ++ [([],w)] ++ [(a,[])],e)).length =
      (point (t,d)).length + 4*w.length + 4*a.length + 12 + e.length - d.length := by
  simp only [point,record,List.length_append,GraphWire.frame_length,pack_len,body_append,
    WordAlgorithmTrace.body_cons,WordAlgorithmTrace.body_nil,
    List.length_cons,List.length_nil]
  omega

theorem growth (u v : Bits k) (x : Point) (eq : read P A n live j t c w u v = some x) :
    (point x).length ≤ (point (t,c)).length +
      (4*w.length + 16 + (SenderMachine.observer A).fuel n) := by
  let o := obs P A n j t c u
  let p := second P A n j t w o v
  have present : answer live t w o p = some x := eq
  unfold answer at present
  split at present
  · rename_i both
    simp only [Bool.and_eq_true,proceed,liveReply,decide_eq_true_eq] at both
    have empty : msg o = [] := List.isEmpty_iff.mp both.1.1.2
    have shape : (msg p).length = 1 := both.2.1.2
    have size : (ctrl p).length ≤ (SenderMachine.observer A).fuel n := by
      have pos : p.isSome := both.2.1.1
      obtain ⟨⟨m,d⟩,hp⟩ := Option.isSome_iff_exists.mp pos
      rw [hp]
      exact (SenderMachine.send_lengths P A n (j+1) (extend t w o) (ctrl o)
        ((R).decode (j+1) (extend t w o) (ctrl o) v) hp).2
    rw [← Option.some.inj present,extend,extend,empty,increment t w (msg p) c (ctrl p)]
    omega
  · contradiction

end
end OwfCommit.RowSynthesisOutcome
