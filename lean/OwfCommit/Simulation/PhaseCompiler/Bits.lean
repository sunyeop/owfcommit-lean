import OwfCommit.Simulation.PhaseCompiler.Tree
import OwfCommit.Circuits.Gates.GateStream

/-! Bit-for-bit specification of both phase streams, including markers,
inverse bits, the reversed gate order and the two terminators. -/
namespace OwfCommit.RewindCompilerBits

open FiniteGateSet CanonicalFlagCoordinates CanonicalPhaseWords
open SZKPhaseToggle FiniteFlagPhase
open RewindCompilerTree GateStream SimulatorCost
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def packet (inv : Bool) (g : Raw) := true :: encodeStep ⟨g,inv⟩

def oriented (inv : Bool) (g : List Raw) := if inv then g.reverse else g

def traceBits (inv : Bool) (g : List Raw) := (oriented inv g).flatMap (packet inv)

def flipRange (a n : ℕ) := (List.range' a n).map Raw.x

def markBits (a : ℕ) := packet false (.t a) ++ packet false (.t a)

theorem append_fwd (a b : List Raw) :
    traceBits false (a ++ b) = traceBits false a ++ traceBits false b := by
  simp [traceBits,oriented]

theorem append_rev (a b : List Raw) :
    traceBits true (a ++ b) = traceBits true b ++ traceBits true a := by
  simp [traceBits,oriented]

@[simp] theorem single (inv : Bool) (g : Raw) : traceBits inv [g] = packet inv g := by
  cases inv <;> simp [traceBits,oriented]

theorem encode_flat (xs : List RawStep) :
    encodeWord xs = xs.flatMap (fun r => true :: encodeStep r) ++ [false] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [encodeWord,ih,List.append_assoc]

theorem matching (p t : ℕ) (h : 0 < t) :
    encodeWord ((matchWord p t h).map rawStep) = markBits (p+2) ++ [false] := by
  rw [encode_flat]
  change packet false (.t (p+2)) ++ (packet false (.t (p+2)) ++ []) ++ _ = _
  rw [List.append_nil]
  rfl

theorem circuit_bits {q : ℕ} (xs : List (Toggle (Fin q))) (flag : Fin q) :
    let g := xs.map (fun x => (lowerToggle x).raw)
    encodeWord ((computePhase (reversibleWord xs) flag).map rawStep) =
      traceBits false g ++ markBits flag.val ++ traceBits true g ++ [false] := by
  rw [encode_flat]
  simp [computePhase,mark,backward,reversibleWord,List.map_map,← List.map_reverse,
    traceBits,oriented,List.flatMap_map,Function.comp_def,markBits,packet,rawStep,stepOf,Local.raw]

theorem zero_bits (p t : ℕ) (h : 0 < t) :
    let g := (root p t).gates
    let xs := flipRange (p+2) t
    encodeWord ((zeroWord p t).map rawStep) =
      traceBits false xs ++ traceBits false g ++ markBits 0 ++
        traceBits true g ++ traceBits true xs ++ [false] := by
  rw [zeroWord_eq,zeroWorkspace,circuit_bits]
  dsimp only
  rw [List.map_append,root_eq p t h]
  have flips : ((workspaceControls p t).map xToggle).map (fun x => (lowerToggle x).raw) =
      flipRange (p+2) t := by
    rw [flipRange,← coordinates,List.map_map,List.map_map]
    rfl
  rw [flips,append_fwd,append_rev]
  simp [List.append_assoc,cleanBit]

end OwfCommit.RewindCompilerBits
