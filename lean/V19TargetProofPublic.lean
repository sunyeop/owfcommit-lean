import V19TargetProofPacket
import V19IndexedWireHash
import V19LengthProofEndpoint

/-! The public bit-string index and the base hash for the native commitment interface. The later interpreter replaces both response kernels by the compiled sender code. -/
namespace OwfCommit.V19TargetProofPublic

open V19TargetProofPacket V19PublicKey
open NativeTargetHash (Family)
open V19LengthProofEndpoint (Instance)
open ShiftedTargetHash (Blocks compressionCopies)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

abbrev Labelled (a b k n : ℕ) :=
  PMF (Blocks a (compressionCopies n a b) × ℕ) ×
  (Bits k → Bits a → Blocks a (compressionCopies n a b) → ℕ →
    PMF (Option (Blocks a (compressionCopies n a b))))

variable (L : Instance)

def base : Family where
  input n := input (L.v n) n
  output n := output (L.v n) n
  compresses _ := compress _ _
  Key n := Bits (keyWidth (L.v n) n)
  keygen _ := PMF.uniformOfFintype _
  hash n := (family (L.g n) n).eval
  Attack := (n : ℕ) → Labelled (input (L.v n) n) (output (L.v n) n) (keyWidth (L.v n) n) n
  Memory _ _ := ℕ
  first a n := (a n).1
  second a n := (a n).2

def index : Index (base L) where
  length n := keyWidth (L.v n) n
  index _ := Equiv.refl _
  uniform _ := PMF.map_id _

theorem gap (n : ℕ) : (base L).input n - (base L).output n = block (L.v n) n + 1 := by
  change input (L.v n) n - output (L.v n) n = _
  unfold input depth
  omega

end
end OwfCommit.V19TargetProofPublic
