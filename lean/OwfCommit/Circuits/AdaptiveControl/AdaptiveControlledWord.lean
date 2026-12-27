import OwfCommit.Opening.OpeningNativeControl
import OwfCommit.Extraction.CHV.StartupWirePadding

/-! A saved bit routes a coherent computation to either of two literal gate
words. Both branches restore the common scratch and retain the selector. -/
namespace OwfCommit.AdaptiveControlledWord

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open OpeningNativeControl (bits dataWire enableWire scratchWire encoding)
open OpeningControlledGate (Word)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open private OwfCommit.GateStream.validate_word_raw from OwfCommit.Circuits.Gates.GateStream
open private OwfCommit.OpeningNativeControl.data_ne_enable
  OwfCommit.OpeningNativeControl.enable_ne_scratch from OwfCommit.Opening.OpeningNativeControl
open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors

local notation "E[" width "," b "]" => ProverResponseLaw.insert (encoding (q := width) b)

private def flip (q : ℕ) : Word (q+2) := [stepOf (.x (enableWire q))]

private def negative {q : ℕ} (code : Word q) : Word (q+2) :=
  flip q ++ OpeningNativeControl.word code ++ flip q

/-- Temporarily invert the saved selector to run the zero branch, restore
it, then run the one branch. The compiler only traverses the two words. -/
def word {q : ℕ} (branches : Bool → Word q) : Word (q+2) :=
  negative (branches false) ++ OpeningNativeControl.word (branches true)

def raw {q : ℕ} (branches : Bool → Word q) : List RawStep := (word branches).map GateStream.rawStep

@[simp] theorem decode_raw {q : ℕ} (branches : Bool → Word q) :
    (raw branches).mapM (decodeStep (q+2)) = some (word branches) :=
  OwfCommit.GateStream.validate_word_raw _

theorem word_length {q : ℕ} (branches : Bool → Word q) :
    (word branches).length ≤ 64 * ((branches false).length + (branches true).length) + 2 := by
  have h0 := OpeningNativeControl.word_length (branches false)
  have h1 := OpeningNativeControl.word_length (branches true)
  simp only [word,negative,flip,List.length_append,List.length_cons,List.length_nil]
  omega

private theorem flip_bits {q : ℕ} (b : Bool) (x : Bits q) :
    Function.update (bits b x) (enableWire q) (!(bits b x (enableWire q))) = bits (!b) x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j : Fin 2 => ?_) i
  · rw [Function.update_of_ne (OwfCommit.OpeningNativeControl.data_ne_enable j)]
    simp
  · fin_cases j
    · change Function.update (bits b x) (enableWire q) (!(bits b x (enableWire q))) (enableWire q) =
        bits (!b) x (enableWire q)
      simp
    · change Function.update (bits b x) (enableWire q) (!(bits b x (enableWire q))) (scratchWire q) =
        bits (!b) x (scratchWire q)
      rw [Function.update_of_ne (OwfCommit.OpeningNativeControl.enable_ne_scratch q).symm]
      simp

noncomputable section
open scoped Classical

private theorem flip_initialized {q : ℕ} (b : Bool) : run (flip q) * E[q,b] = E[q,!b] := by
  ext i j : 1
  obtain ⟨x,rfl⟩ := (basis q).surjective j
  obtain ⟨y,rfl⟩ := (basis (q+2)).surjective i
  rw [OwfCommit.NativeResponseSectors.multiply_insert,OpeningNativeControl.encoding_at]
  simp only [flip,run,Matrix.one_mul,step_forward,x_entry,flip_bits,OpeningNativeControl.encoding_at,
    ProverResponseLaw.insert,(basis (q+2)).injective.eq_iff]

private theorem negative_initialized {q : ℕ} (code : Word q) (b : Bool) :
    run (negative code) * E[q,b] = E[q,b] * (if b then 1 else run code) := by
  simp only [negative,run_append,Matrix.mul_assoc,flip_initialized,OpeningNativeControl.initialized]
  rw [← Matrix.mul_assoc,flip_initialized,Bool.not_not]
  cases b <;> rfl

/-- Equality on all initialized columns retains the exact selector value
and restores the scratch to zero for either branch. -/
theorem initialized {q : ℕ} (branches : Bool → Word q) (b : Bool) :
    run (word branches) * E[q,b] = E[q,b] * run (branches b) := by
  rw [word,run_append,Matrix.mul_assoc,negative_initialized,← Matrix.mul_assoc,OpeningNativeControl.initialized,
    Matrix.mul_assoc]
  cases b <;> simp

/-- Arbitrary complex amplitudes in the two selector sectors evolve
together under the same word. -/
theorem coherent {q d : ℕ} (branches : Bool → Word q) (low high : Matrix (Fin (2^q)) (Fin d) ℂ) :
    run (word branches) * (E[q,false] * low + E[q,true] * high) =
      E[q,false] * (run (branches false) * low) + E[q,true] * (run (branches true) * high) := by
  rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,initialized,initialized,
    Matrix.mul_assoc,Matrix.mul_assoc]

open private OwfCommit.NativeResponseSectors.insert_mul_outside from OwfCommit.Extraction.NativeResponseSectors

/-- The physical word never transfers an initialized column to the wrong
selector sector. Off-diagonal density blocks are treated separately. -/
theorem cross_sector_zero {q : ℕ} (branches : Bool → Word q) (a b : Bool) (different : a ≠ b)
    (i j : Fin (2^q)) : run (word branches) (encoding a i) (encoding b j) = 0 := by
  have h := congrArg (fun M : Matrix (Fin (2^(q+2))) (Fin (2^q)) ℂ => M (encoding a i) j)
    (initialized branches b)
  change (run (word branches) * E[q,b]) (encoding a i) j = (E[q,b] * run (branches b)) (encoding a i) j at h
  rw [OwfCommit.NativeResponseSectors.multiply_insert] at h
  rw [h]
  apply OwfCommit.NativeResponseSectors.insert_mul_outside
  rintro ⟨u,same⟩
  have selector (c : Bool) (k : Fin (2^q)) : (basis (q+2)).symm (encoding c k) (enableWire q) = c := by
    obtain ⟨x,rfl⟩ := (basis q).surjective k
    simp
  have eq := congrArg (fun k => (basis (q+2)).symm k (enableWire q)) same
  exact different ((selector a i).symm.trans (eq.symm.trans (selector b u)))

/-- Preserve a selector matrix block on arbitrary joint input. Taking
different values for `a` and `b` gives the exact off-diagonal evolution. -/
theorem block_with_reference {q : ℕ} (branches : Bool → Word q) (r : ℕ) (a b : Bool)
    (ρ : Operator (2^q*r)) :
    let U := RewindCircuit.extend r (run (word branches))
    let Ea := RewindCircuit.extend r E[q,a]
    let Eb := RewindCircuit.extend r E[q,b]
    let A := RewindCircuit.extend r (run (branches a))
    let B := RewindCircuit.extend r (run (branches b))
    U * (Ea * ρ * Ebᴴ) * Uᴴ = Ea * (A * ρ * Bᴴ) * Ebᴴ := by
  dsimp only
  have point (v : Bool) : RewindCircuit.extend r (run (word branches)) * RewindCircuit.extend r E[q,v] =
      RewindCircuit.extend r E[q,v] * RewindCircuit.extend r (run (branches v)) := by
    rw [← RewindCircuit.extend_mul,← RewindCircuit.extend_mul,initialized]
  calc
    _ = (RewindCircuit.extend r (run (word branches)) * RewindCircuit.extend r E[q,a]) * ρ *
        (RewindCircuit.extend r (run (word branches)) * RewindCircuit.extend r E[q,b])ᴴ := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [point a,point b,Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]

end

section Padding

open CHVStartupWirePadding (padWord pairBasis)

private theorem padDim {q m : ℕ} (fit : q ≤ m) : 2^(q+(m-q)) = 2^m :=
  congrArg (2^·) (Nat.add_sub_of_le fit)

private def resize {a b : ℕ} (same : a = b) (code : List (Step gates a)) : List (Step gates b) :=
  same ▸ code

/-- Extend addresses by idle suffix wires to put both branches on the same
physical workspace. Existing private and response addresses are preserved. -/
def padTo {q m : ℕ} (fit : q ≤ m) (code : Word q) : Word m :=
  resize (padDim fit) (padWord (m-q) code)

@[simp] theorem padTo_length {q m : ℕ} (fit : q ≤ m) (code : Word q) :
    (padTo fit code).length = code.length := by
  have h {a b : ℕ} (same : a = b) (code : List (Step gates a)) : (resize same code).length = code.length := by
    subst b
    rfl
  rw [padTo,h,CHVStartupWirePadding.padWord_length]

def padded {width : Bool → ℕ} {m : ℕ} (fit : ∀ b, width b ≤ m) (branches : ∀ b, Word (width b)) :
    Word (m+2) := word fun b => padTo (fit b) (branches b)

def paddedRaw {width : Bool → ℕ} {m : ℕ} (fit : ∀ b, width b ≤ m) (branches : ∀ b, Word (width b)) :
    List RawStep := (padded fit branches).map GateStream.rawStep

@[simp] theorem decode_paddedRaw {width : Bool → ℕ} {m : ℕ} (fit : ∀ b, width b ≤ m)
    (branches : ∀ b, Word (width b)) : (paddedRaw fit branches).mapM (decodeStep (m+2)) =
      some (padded fit branches) := OwfCommit.GateStream.validate_word_raw _

theorem padded_length {width : Bool → ℕ} {m : ℕ} (fit : ∀ b, width b ≤ m) (branches : ∀ b, Word (width b)) :
    (padded fit branches).length ≤ 64 * ((branches false).length + (branches true).length) + 2 := by
  simpa only [padded,padTo_length] using word_length (fun b => padTo (fit b) (branches b))

/-- The common-register coordinate preserves both the original word's basis
label and an arbitrary basis label of the idle suffix. -/
def paddedCoord {q m : ℕ} (fit : q ≤ m) (i : Fin (2^q)) (u : Fin (2^(m-q))) : Fin (2^m) :=
  Fin.cast (padDim fit) (pairBasis q (m-q) (i,u))

noncomputable section
open scoped Classical
open private OwfCommit.NativeResponseSectors.insert_mul_entry from OwfCommit.Extraction.NativeResponseSectors

private theorem resize_entry {a b : ℕ} (same : a = b) (code : List (Step gates a)) (i j : Fin a) :
    run (resize same code) (Fin.cast same i) (Fin.cast same j) = run code i j := by
  subst b
  rfl

/-- The same initialized equation holds on the full common workspace, with
arbitrary suffix inputs and no restriction on their correlations. -/
theorem padded_initialized {width : Bool → ℕ} {m : ℕ} (fit : ∀ b, width b ≤ m)
    (branches : ∀ b, Word (width b)) (b : Bool) :
    run (padded fit branches) * E[m,b] = E[m,b] * run (padTo (fit b) (branches b)) :=
  initialized (fun k => padTo (fit k) (branches k)) b

/-- Inside the chosen selector sector, the switch executes the original
word and acts as the identity on all added suffix bits. -/
theorem padded_entry {width : Bool → ℕ} {m : ℕ} (fit : ∀ b, width b ≤ m)
    (branches : ∀ b, Word (width b)) (b : Bool) (i j : Fin (2^width b)) (u v : Fin (2^(m-width b))) :
    run (padded fit branches) (encoding b (paddedCoord (fit b) i u)) (encoding b (paddedCoord (fit b) j v)) =
      if u = v then run (branches b) i j else 0 := by
  have h := congrArg (fun M : Matrix (Fin (2^(m+2))) (Fin (2^m)) ℂ =>
    M (encoding b (paddedCoord (fit b) i u)) (paddedCoord (fit b) j v))
    (padded_initialized fit branches b)
  change ((run (padded fit branches)) * E[m,b]) _ _ = (E[m,b] * run (padTo (fit b) (branches b))) _ _ at h
  rw [OwfCommit.NativeResponseSectors.multiply_insert,OwfCommit.NativeResponseSectors.insert_mul_entry] at h
  rw [h,padTo,paddedCoord,paddedCoord,resize_entry,CHVStartupWirePadding.run_pad_entry]

end
end Padding
end OwfCommit.AdaptiveControlledWord
