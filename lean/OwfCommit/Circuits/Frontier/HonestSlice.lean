import OwfCommit.Circuits.Frontier.HonestDevice

/-!
# Coherent action on any fixed-length collection of legal packets

The actual external circuit acts on the whole encoded input subspace at
once. Input coordinates may be in superposition and correlated with an
arbitrary reference. The output embedding uses the specified protocol
word, keeps the input, and restores all auxiliary wires to zero.
-/

namespace OwfCommit.FrontierCircuit.Honest

open CircuitClassical (data slot)
open CircuitBasis (input)
open UniformInverter (zeroBasis)
open CHVStartupWirePadding (pairBasis)
open FiniteGateSet (basis)
open ProverResponseLaw (insert)
open RewindCircuit (extend extend_mul)
open Matrix
open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors
open private OwfCommit.ProverResponseLaw.insert_isometry from OwfCommit.Arguments.Graph.ProverResponseLaw

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500

variable {X : Type} {u v : X → Message} {r : X → ℕ} {n d : ℕ}

/-- The physical packets must be distinct. Their protocol outputs need
not be distinct, since the input register is retained. -/
structure Slice (u : X → Message) (n d : ℕ) where
  sample : Fin d → X
  bits : Fin d ↪ Bits n
  word : ∀ i, List.ofFn (bits i) = u (sample i)

namespace Slice

variable (S : Slice u n d) {c : ℕ → ℕ} (B : Control.Static (data c))

def embed (z : Fin d → Fin (2^data c n)) : Fin d ↪ Fin (2^B.wires n) where
  toFun i := input (data c n) (B.extra n) (S.bits i) (z i)
  inj' i j h := by
    have e := congrArg Prod.snd ((pairBasis (data c n) (n+B.extra n)).injective h)
    have a := (basis (n+B.extra n)).injective e
    apply S.bits.injective
    funext k
    simpa only [Fin.append_left] using congrFun a (Fin.castAdd (B.extra n) k)

def start : Fin d ↪ Fin (2^B.wires n) := S.embed B (fun _ => zeroBasis _)

def finish (out : X → Message) : Fin d ↪ Fin (2^B.wires n) :=
  S.embed B (fun i => slot (fun _ => out (S.sample i)) c n (S.bits i))

theorem start_bits (i : Fin d) :
    List.ofFn ((basis _).symm (S.start B i)) =
      List.replicate (data c n) false ++ u (S.sample i) ++ List.replicate (B.extra n) false := by
  have eq := CircuitClassical.source_desc B n (S.bits i)
  rw [S.word] at eq
  exact eq

theorem finish_bits (out : X → Message) (i : Fin d) :
    List.ofFn ((basis _).symm (S.finish B out i)) =
      List.ofFn (CircuitNP.seed (c n) (out (S.sample i))) ++ u (S.sample i) ++
        List.replicate (B.extra n) false := by
  have eq := CircuitClassical.target_desc (fun _ => out (S.sample i)) B n (S.bits i)
  rw [S.word] at eq
  exact eq

theorem isometries (out : X → Message) :
    (insert (S.start B))ᴴ * insert (S.start B) = 1 ∧
    (insert (S.finish B out))ᴴ * insert (S.finish B out) = 1 :=
  ⟨OwfCommit.ProverResponseLaw.insert_isometry _,OwfCommit.ProverResponseLaw.insert_isometry _⟩

end Slice

namespace Program

variable (U : Program r u v) (S : Slice u n d)

theorem entry (j : Fin (2^U.device.block.wires n)) (i : Fin d) :
    operator (U.device.block.atSize n) j (S.start U.device.block i) =
      if j = S.finish U.device.block v i then 1 else 0 := by
  have e := U.device.exact.entry n (S.bits i) j
  unfold CircuitClassical.target CircuitClassical.slot CircuitClassical.output at e
  rw [S.word,U.correct] at e
  exact e

theorem action :
    operator (U.device.block.atSize n) * insert (S.start U.device.block) =
      insert (S.finish U.device.block v) := by
  ext j i : 1
  rw [OwfCommit.NativeResponseSectors.multiply_insert]
  exact U.entry S j i

theorem joint (k : ℕ) (ρ : Operator (d*k)) :
    let I := extend k (insert (S.start U.device.block))
    let O := extend k (insert (S.finish U.device.block v))
    let V := extend k (operator (U.device.block.atSize n))
    V * (I * ρ * Iᴴ) * Vᴴ = O * ρ * Oᴴ := by
  dsimp only
  rw [← U.action S,extend_mul,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end Program
end
end OwfCommit.FrontierCircuit.Honest
