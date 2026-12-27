import OwfCommit.Opening.TerminalCircuit.Arm
import OwfCommit.Simulation.Coherent.Scatter
import OwfCommit.Simulation.Coherent.Shape

/-! Placement of a gate word on the leading wires of a padded block.
The remaining wires may hold an arbitrary coherent record. -/
namespace OwfCommit.TerminalCircuitPack

open ClassicalInteraction Matrix ProverResponseLaw SimulatorCost FiniteGateSet
open TerminalCircuitArm (Arm Coord desc desc_inj desc_length)
open StackProgramCode (Word)
open VerifierInputWalk (Steps)
open CoherentSimulationShape (bits of_bits zeroes zeroes_add)
open CoherentSimulationPlace (Map finish)
open CoherentSimulationScatter (put aligned run_put)
open CircuitWiring (rename)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 1900

variable {p q r : ℕ}

def index (p : ℕ) (v : Word) := basis p (bits p v)

theorem desc_index {v : Word} (len : v.length = p) : desc (index p v) = v := by
  rw [desc,index,Equiv.symm_apply_apply,of_bits len]

theorem index_desc (a : Coord p) : index p (desc a) = a :=
  desc_inj (desc_index (desc_length a))

def read (p : ℕ) (a : Coord q) : Coord p := index p ((desc a).take p)

def slot (p q : ℕ) (v : Word) (len : p+v.length = q) : Coord p ↪ Coord q where
  toFun a := index q (desc a ++ v)
  inj' := by
    intro i j h
    have eq := congrArg (desc (q := q)) h
    dsimp only at eq
    rw [desc_index (by simp [len]),desc_index (by simp [len])] at eq
    exact desc_inj (List.append_cancel_right eq)

theorem desc_slot (v : Word) (len : p+v.length = q) (a : Coord p) :
    desc (slot p q v len a) = desc a ++ v := desc_index (by simp [len])

theorem read_slot (v : Word) (len : p+v.length = q) (a : Coord p) :
    read p (slot p q v len a) = a := by
  rw [read,desc_slot,show (desc a ++ v).take p = desc a from by
    simpa only [desc_length] using (show (desc a ++ v).take (desc a).length = desc a from List.take_left),index_desc]

theorem drop_slot (v : Word) (len : p+v.length = q) (a : Coord p) :
    (desc (slot p q v len a)).drop p = v := by
  rw [desc_slot]
  simpa only [desc_length] using (show (desc a ++ v).drop (desc a).length = v from List.drop_left)

theorem disjoint {v w : Word} (hv : p+v.length = q) (hw : p+w.length = q)
    (ne : v ≠ w) (a b : Coord p) : slot p q v hv a ≠ slot p q w hw b := by
  intro same
  exact ne ((drop_slot v hv a).symm.trans ((congrArg (fun i => (desc i).drop p) same).trans
    (drop_slot w hw b)))

theorem slot_eq {v : Word} (hv : p+v.length = q) :
    put (.use p .stop) (m := p) rfl (n := q) (by change p+0 ≤ q; omega) (slot p q v hv 0) =
      slot p q v hv := by
  apply Function.Embedding.ext
  intro i
  have sync : CoherentSimulationPlace.Sync (.use p .stop) (desc (0 : Coord p)) (desc i)
      (desc (slot p q v hv 0)) (desc (slot p q v hv i)) := by
    rw [desc_slot,desc_slot]
    have h := (finish v).part (n := p) (desc (0 : Coord p)) (desc i) (desc_length _) (desc_length _)
    simpa only [List.append_nil] using h
  exact (aligned (x := (0 : Coord p)) (y := i) (a := slot p q v hv 0) (b := slot p q v hv i)
    sync rfl (by change p+0 ≤ q; omega)).2

def lift (hle : p ≤ q) (g : Steps p) : Steps q :=
  rename ((Map.use p .stop).wire (m := p) rfl (n := q) hle) g

theorem run_lift (hle : p ≤ q) (g : Steps p) (v : Word) (hv : p+v.length = q) :
    run (lift hle g) * insert (slot p q v hv) = insert (slot p q v hv) * run g := by
  have h := run_put (.use p .stop) (m := p) rfl (n := q) hle (slot p q v hv 0) g
  rw [slot_eq hv] at h
  exact h

def blank (hle : p ≤ q) : Coord p ↪ Coord q := slot p q (zeroes (q-p)) (by simp [hle])

theorem desc_blank (hle : p ≤ q) (i : Coord p) :
    desc (blank hle i) = desc i ++ zeroes (q-p) := desc_slot _ _ _

theorem blank_of_eq (hle : p ≤ q) (E : Coord p ↪ Coord q)
    (ok : ∀ i, desc (E i) = desc i ++ zeroes (q-p)) : E = blank hle := by
  apply Function.Embedding.ext
  intro i
  exact desc_inj ((ok i).trans (desc_blank hle i).symm)

theorem blank_trans (h : p ≤ q) (l : q ≤ r) :
    (blank h).trans (blank l) = blank (h.trans l) := by
  apply blank_of_eq
  intro i
  rw [Function.Embedding.trans_apply,desc_blank,desc_blank,List.append_assoc,← zeroes_add]
  rw [show q-p + (r-q) = r-p by omega]

theorem blank_position (p k : ℕ) :
    ArgumentImplementationPad.position p k = blank (Nat.le_add_right p k) := by
  apply blank_of_eq
  intro i
  rw [TerminalCircuitArm.desc_position,Nat.add_sub_cancel_left]
  rfl

theorem fits (a : Arm p) : p ≤ a.q := by
  have h := congrArg List.length (a.blank 0)
  simp only [desc_length,List.length_append,List.length_replicate] at h
  omega

theorem input_eq (a : Arm p) : a.input = blank (fits a) := blank_of_eq _ _ a.blank

end
end OwfCommit.TerminalCircuitPack
