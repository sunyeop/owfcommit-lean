import OwfCommit.Circuits.Frontier.Physical
import OwfCommit.Circuits.Gates.GateStream

/-!
# Reading addressed physical instructions in the Frontier semantics

The byte format is shared. The two interpreters check wire addresses
independently. Non-phase instructions use GateCode.toPlacedGate? and
T uses a one-wire placement. The inverse bit takes the adjoint of the
placed gate. No original-machine evaluator is used by this parser.
-/
namespace OwfCommit.FrontierCircuit

open Cslib.Quantum (GateCode PlacedGate Circuit)
open FiniteGateSet (Raw RawStep Local decode decodeStep raw_of_decode)
open GateStream (rawStep)
open VerifierInputWalk (Steps)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {q : ℕ}

def gateAt (q : ℕ) : Raw → Option (PlacedGate q)
  | .t i => if h : i < q then some (phaseAt ⟨i,h⟩) else none
  | g => (code g).bind (GateCode.toPlacedGate? q)

def read (q : ℕ) (s : RawStep) : Option (PlacedGate q) :=
  (gateAt q s.gate).map fun p => if s.inverse then adjoint p else p

def program (q : ℕ) (l : List RawStep) : Circuit q := l.filterMap (read q)

def Legal (q : ℕ) (l : List RawStep) := ∀ s ∈ l, (read q s).isSome

private theorem shared_code (c : GateCode) (g : Local q) (e : raise g = some c) :
    GateCode.toPlacedGate? q c = some (basic g) := by
  cases g <;> cases e <;> rw [basic,← placed]

theorem common_parse (q : ℕ) (r : Raw) (c : GateCode) (h : code r = some c) :
    GateCode.toPlacedGate? q c = (decode q r).map basic := by
  have eq : lower q c = decode q r := by rw [lower,(raw_code c r).mpr h]; rfl
  rw [← eq]
  cases hx : lower q c with
  | none =>
    have e := same_parser q c
    cases hy : GateCode.toPlacedGate? q c <;> simp [hx,hy] at *
  | some g => exact shared_code c g ((lower_iff _ _).mp hx)

theorem gateAt_eq (q : ℕ) (r : Raw) :
    gateAt q r = (decode q r).map basic := by
  cases r with
  | h i => exact common_parse q (.h i) ⟨true,i,[]⟩ rfl
  | x i => exact common_parse q (.x i) ⟨false,i,[]⟩ rfl
  | cnot a t => exact common_parse q (.cnot a t) ⟨false,t,[a]⟩ rfl
  | toffoli a b t => exact common_parse q (.toffoli a b t) ⟨false,t,[a,b]⟩ rfl
  | t i =>
    by_cases hi : i < q
    · have e : decode q (.t i) = some (.t ⟨i,hi⟩) :=
        FiniteGateSet.decode_raw (Local.t ⟨i,hi⟩)
      rw [gateAt,dite_eq_left hi,e]
      rfl
    · have e : (decode q (.t i)).isSome = false := by
        change (Raw.t i).valid q = false
        simp [hi]
      rw [gateAt,dite_eq_right hi]
      cases hd : decode q (.t i) <;> simp [hd] at *

theorem read_eq (q : ℕ) (s : RawStep) :
    read q s = (decodeStep q s).map physical := by
  rw [read,gateAt_eq,decodeStep]
  cases decode q s.gate <;> rfl

theorem program_eq (q : ℕ) (l : List RawStep) :
    program q l = interpret (l.filterMap (decodeStep q)) := by
  simp only [program,interpret,List.map_filterMap,read_eq]

theorem emitted (w : Steps q) :
    (w.map rawStep).filterMap (decodeStep q) = w := by
  induction w with
  | nil => rfl
  | cons s w ih => simp [ih]

theorem legal (w : Steps q) : Legal q (w.map rawStep) := by
  intro s h
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
  simp [read_eq]

theorem parse_emit (w : Steps q) : program q (w.map rawStep) = interpret w := by
  rw [program_eq,emitted]

theorem raw_of_read {s : RawStep} {g : UniformInverter.PhysicalStep q}
    (e : decodeStep q s = some g) : rawStep g = s := by
  obtain ⟨r,b⟩ := s
  obtain ⟨a,h,rfl⟩ := Option.map_eq_some_iff.mp e
  exact congrArg (fun t => RawStep.mk t b) (raw_of_decode h)

theorem encode_parse (l : List RawStep) (h : Legal q l) :
    (l.filterMap (decodeStep q)).map rawStep = l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have e := h s (by simp)
    rw [read_eq,Option.isSome_map] at e
    obtain ⟨g,b⟩ := Option.isSome_iff_exists.mp e
    have t : (s :: l).filterMap (decodeStep q) = g :: l.filterMap (decodeStep q) := by
      simp [b]
    rw [t,List.map_cons,raw_of_read b,ih (fun r hr => h r (List.mem_cons_of_mem _ hr))]

end
end OwfCommit.FrontierCircuit
