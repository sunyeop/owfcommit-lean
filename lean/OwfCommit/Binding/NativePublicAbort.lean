import OwfCommit.Trees.NativeHonestTree
import OwfCommit.Commitment.PublicStop
import OwfCommit.Commitment.TwoPhaseReplay

/-! Differential regression for the original and stopped Lean decoders. -/
namespace OwfCommit.NativePublicAbort

open HonestOpening TwoPhaseCommitment NativeHonestTree

/-- An empty challenge has no pivot bit, regardless of the node width. -/
theorem empty_row_invalid (suffix position : ℕ) :
    InteractiveHashing.decodeRow suffix position [] = none := by
  simp [InteractiveHashing.decodeRow]

/-- The empty first challenge causes the native row interpreter to abort. -/
theorem empty_row_aborts {m k position : ℕ} (label : Bits (k+m+1)) (rest : Transcript) :
    process (m+1) k position label (([],[]) :: rest) = .abort :=
  malformed_row_aborts [] label (empty_row_invalid _ _) rest

section Decoder

variable {H : Primitives} {input r₁ r₂ sender receiver : ℕ}
  (S : CopySetup H input) (T : TreeCode H input r₁ r₂ sender receiver)

/-- Append well-typed branch-one fields to a formal decoder test prefix. -/
def branch1History (b : Bool) (mask σ : Bits (input+1)) (key : Bits S.keyWidth)
    (seed : Bits S.seedWidth) (first : Transcript) : Transcript :=
  first ++ [(List.ofFn mask,List.ofFn key), (H.targetHash (List.ofFn key) (List.ofFn σ),[false]),
    (List.ofFn seed ++ [b.xor (H.bitHash (List.ofFn seed) (List.ofFn σ))],[true])] ++
    List.replicate (r₂+1) ([],[])

private theorem drop_first (p tail : Transcript) (hp : p.length = r₁) : (p ++ tail).drop r₁ = tail := by
  rw [← hp]
  simp

/-- The original branch-one decoder consults the first phase length. -/
theorem unguarded_decode (b : Bool) (mask σ : Bits (input+1)) (key : Bits S.keyWidth)
    (seed : Bits S.seedWidth) (first : Transcript) (size : first.length = r₁) :
    (S.copyCode T).decode (branch1History (r₂ := r₂) S b mask σ key seed first) (b :: List.ofFn σ) =
      some (.branch1 b (List.ofFn key) (List.ofFn seed) σ (H.targetHash (List.ofFn key) (List.ofFn σ))
        (b.xor (H.bitHash (List.ofFn seed) (List.ofFn σ)))) := by
  have len : (branch1History (r₂ := r₂) S b mask σ key seed first).length =
      CopySetup.rounds (r₁ := r₁) (r₂ := r₂) := by
    simp [branch1History, CopySetup.rounds, size]
    omega
  have packet := GraphWire.takeExact_append (List.ofFn seed)
    [b.xor (H.bitHash (List.ofFn seed) (List.ofFn σ))]
  rw [List.length_ofFn] at packet
  change (if (branch1History (r₂ := r₂) S b mask σ key seed first).length ≠
    CopySetup.rounds (r₁ := r₁) (r₂ := r₂) then none else _) = _
  rw [ite_eq_right (fun h => h len)]
  simp [-List.ofFn_succ, branch1History, List.append_assoc, CopySetup.parseHeader, drop_first _ _ size,
    S.hashWidth]
  change ((match GraphWire.takeExact S.seedWidth
      (List.ofFn seed ++ [b.xor (H.bitHash (List.ofFn seed) (List.ofFn σ))]) with
    | some (word, [p]) => (InteractiveHashing.decodeBits S.seedWidth word).map fun s => (s,p)
    | _ => none).bind _) = _
  rw [packet]
  simp [-List.ofFn_succ]

/-- On the same test input, the old verifier accepts and a stop rule
rejecting the first empty row rejects. -/
theorem compare_decoders (rule : PublicStop.Rule) (n : ℕ) (reject : rule.valid n [([],[])] = false)
    (b : Bool) (mask σ : Bits (input+1)) (key : Bits S.keyWidth) (seed : Bits S.seedWidth)
    (tail : Transcript) (size : ((([],[]) : Message × Message) :: tail).length = r₁) :
    let t := branch1History (r₂ := r₂) S b mask σ key seed (([],[]) :: tail)
    let w := b :: List.ofFn σ
    (TwoPhaseReplay.protocol S T).verify n t b w = true ∧
      (rule.protocol (TwoPhaseReplay.protocol S T)).verify n t b w = false := by
  dsimp only
  constructor
  · simp [-List.ofFn_succ, TwoPhaseReplay.protocol, unguarded_decode S T b mask σ key seed _ size,
      Copy.bit, Copy.verify]
  · exact rule.rejected reject _ b _

end Decoder
end OwfCommit.NativePublicAbort
