import OwfCommit.Extraction.PivotCircuit.Plan

/-! Classical equations for the two measured sends. Bad output words,
abort checks, and disabled acknowledgments follow the native semantics. -/
namespace OwfCommit.PivotCircuitResponse

open ClassicalInteraction NativeSenderOpening
open CHVWireOracle CHVPivotColumnsNative PivotCircuitPlan
open SenderMachine (Program)
open VerifierInputLoad (gatesOf)
open scoped Classical
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2000

open private OwfCommit.CHVWireOracle.bitReport from OwfCommit.Extraction.CHV.WireOracle

abbrev Report := Option (Message × Message)
abbrev Mid := Option (Message × Transcript × Message)
def msg (o : Report) : Message := (o.getD ([],[])).1
def ctrl (o : Report) : Message := (o.getD ([],[])).2
def extend (t : Transcript) (w : Message) (o : Report) := t ++ [(msg o,w)]

def proceed (live : Transcript → Bool) (t : Transcript) (w : Message) (o : Report) :=
  (o.isSome && (msg o).isEmpty) && live (extend t w o)

def positive (live : Transcript → Bool) (t : Transcript) (o : Report) :=
  (o.isSome && decide (msg o = [true])) && live (extend t [] o)

def route (live : Transcript → Bool) (t : Transcript) (w : Message) (o : Report) : Mid :=
  if proceed live t w o then some (msg o,extend t w o,ctrl o) else none

variable (P : BitProtocol) (A : Program) (n : ℕ) (live : Transcript → Bool)
  (j : ℕ) (t : Transcript) (c w : Message)

local notation "C" => SenderMachine.interpreter.circuit P A n
local notation "R" => registered P A n
local notation "k" => A.gates.fuel n

def obs (v : Bits k) : Report := ((C).send j t c).report ((R).decode j t c v)

theorem first (v : Bits k) :
    (prompt C live j (t,c) w).report ((R).decode j t c v) =
      route live t w (obs P A n j t c v) := by
  change (obs P A n j t c v).bind (fun (m,c') =>
    if m.isEmpty && live (t ++ [(m,w)]) then some (m,t ++ [(m,w)],c') else none) = _
  rcases obs P A n j t c v with _ | ⟨m,c'⟩ <;> rfl

def word (A : Program) (n j : ℕ) (t : Transcript) (c : Message) :=
  (SenderMachine.operation A n (.send n j t c)).1

def nextRequest (o : Report) :=
  if proceed live t w o then gatesOf (some (word A n (j+1) (extend t w o) (ctrl o))) else []

theorem request_eq (v : Bits k) (l : List (Bits k)) :
    gatesOf (requests R live j (t,c) w (v :: l)) =
      nextRequest A n live j t w (obs P A n j t c v) := by
  rw [requests,first,route,nextRequest]
  split <;> rfl

def finalReport (r : Mid) (v : Bits k) : Bool :=
  ((OwfCommit.CHVWireOracle.bitReport C
    ((next C live j r).report (lastRead R live j r v))).map Prod.fst).getD false

theorem last (m : Message) (v : Bits k) :
    finalReport P A n live j (some (m,t,c)) v = positive live t (obs P A n (j+1) t c v) := by
  change ((OwfCommit.CHVWireOracle.bitReport C
    ((obs P A n (j+1) t c v).bind (fun (a,b) =>
      if (a.length == 1) && live (t ++ [(a,[])]) then some (a,t ++ [(a,[])],b)
      else none))).map Prod.fst).getD false = _
  rcases obs P A n (j+1) t c v with _ | ⟨a,b⟩
  · rfl
  cases a with
  | nil => rfl
  | cons e d =>
    cases d with
    | nil => cases h : live (t ++ [([e],[])]) <;> cases e <;>
        simp [positive,extend,msg,h,OwfCommit.CHVWireOracle.bitReport]
    | cons a tail =>
      simp [positive,msg,OwfCommit.CHVWireOracle.bitReport]

def accepts (o : Report) (v : Bits k) :=
  proceed live t w o && positive live (extend t w o)
    (obs P A n (j+1) (extend t w o) (ctrl o) v)

theorem final_eq (o : Report) (v : Bits k) :
    finalReport P A n live j (route live t w o) v = accepts P A n live j t w o v := by
  rw [route,accepts]
  cases eq : proceed live t w o with
  | false => rfl
  | true => exact last P A n live j _ _ _ _

theorem accepted_eq (offset pos d : ℕ) (x : Bits d) (v y : Bits k) :
    (plan R live offset pos d (t,c) x).accept [v,y] =
      accepts P A n live (offset+2*pos) t (InteractiveHashing.encodeRow pos x)
        (obs P A n (offset+2*pos) t c v) y := by
  change finalReport P A n live (offset+2*pos)
    ((prompt C live (offset+2*pos) (t,c) (InteractiveHashing.encodeRow pos x)).report
      ((R).decode (offset+2*pos) t c v)) y = _
  rw [first,final_eq]

end
end OwfCommit.PivotCircuitResponse
