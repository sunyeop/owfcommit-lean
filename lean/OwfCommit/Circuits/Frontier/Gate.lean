import OwfCommit.Frontier.Code
import OwfCommit.Circuits.Gates.FiniteGateSet

/-!
# The shared gate alphabet with CSLib Frontier

The source is the upstream GateCode with its own validity test and
numerical wire addresses. The target is our typed gate register.
The T gate has no code in this fragment. A malformed code is rejected
at exactly the same positions by both decoders.
-/
namespace OwfCommit.FrontierCircuit

open Cslib.Quantum (GateCode PlacedGate)
open FiniteGateSet (Local Raw decode raw_of_decode)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000

def raw : GateCode → Option Raw
  | ⟨true,t,[]⟩ => some (.h t)
  | ⟨false,t,[]⟩ => some (.x t)
  | ⟨false,t,[a]⟩ => some (.cnot a t)
  | ⟨false,t,[a,b]⟩ => some (.toffoli a b t)
  | _ => none

def code : Raw → Option GateCode
  | .h t => some ⟨true,t,[]⟩
  | .x t => some ⟨false,t,[]⟩
  | .cnot a t => some ⟨false,t,[a]⟩
  | .toffoli a b t => some ⟨false,t,[a,b]⟩
  | .t _ => none

def lower (q : ℕ) (c : GateCode) := (raw c).bind (decode q)
def raise {q : ℕ} (g : Local q) := code g.raw

theorem raw_code (c : GateCode) (r : Raw) : raw c = some r ↔ code r = some c := by
  rcases c with ⟨b,t,_ | ⟨u,_ | ⟨v,_ | ⟨w,l⟩⟩⟩⟩ <;>
    cases b <;> cases r <;> simp [raw,code] <;> omega

variable {q : ℕ}

theorem lower_iff (c : GateCode) (g : Local q) :
    lower q c = some g ↔ raise g = some c := by
  rw [lower,raise,← raw_code]
  constructor
  · intro h
    obtain ⟨r,e,d⟩ := Option.bind_eq_some_iff.mp h
    rw [raw_of_decode d,e]
  · intro h
    simp [h]

theorem accepted (c : GateCode) : (lower q c).isSome ↔ GateCode.WellFormed q c := by
  have ok (r : Raw) : (decode q r).isSome = r.valid q := rfl
  rcases c with ⟨b,t,_ | ⟨u,_ | ⟨v,_ | ⟨w,l⟩⟩⟩⟩ <;>
    cases b <;> simp [lower,raw,GateCode.WellFormed,ok] <;> omega

theorem same_parser (q : ℕ) (c : GateCode) :
    (lower q c).isSome = (GateCode.toPlacedGate? q c).isSome := by
  exact Bool.eq_iff_iff.mpr (accepted c |>.trans GateCode.isSome_toPlacedGate?_iff.symm)

theorem covers (g : Local q) (c : GateCode) (h : raise g = some c) :
    GateCode.WellFormed q c := by
  exact (accepted c).mp (Option.isSome_iff_exists.mpr ⟨g,(lower_iff c g).mpr h⟩)

theorem common (g : Local q) : (raise g).isSome ↔ ∀ i, g ≠ .t i := by
  cases g <;> simp [raise,Local.raw,code]

end OwfCommit.FrontierCircuit
