import OwfCommit.Quantum.ControlledOpening
import OwfCommit.Binding.CompilerTarget
import OwfCommit.Trees.ProtocolGrid
import OwfCommit.Commitment.PublicStop

/-! Branch one of the target collision compiler reads its candidate directly
from a verified opening of the stopped, repeated protocol. -/
namespace OwfCommit.CompilerReadout
open HonestOpening TwoPhaseCommitment CompilerTarget ControlledOpening.Circuit
open scoped Classical BigOperators
noncomputable section

section Wire
variable (A : Schedule) (R : PublicStop.Rule) (n : ℕ) (i : Fin (A.copies.count n))
private abbrev X := Bits (A.inputPred n+1)
private abbrev localCode := A.tree n (A.copies.pair n i).1 (A.copies.pair n i).2
private abbrev localWire (t : Transcript) := A.copies.readCopy n t i

def reveal (t : Transcript) (b : Bool) (w : Message) : Option (Bool × X A n) := do
  if !(R.protocol A.copies.protocol).verify n t b w then none else
    let u ← A.copies.copyWitness n w i
    let c ← ((A.setup n).copyCode (localCode A n i)).decode (localWire A n i t) u
    match c with
    | .branch1 bit _ _ x _ _ => some (bit,x)
    | .branch2 .. => none

variable {A R n i}

theorem reveals_valid {t : Transcript} {b : Bool} {w : Message} {v : Bool} {x : X A n}
    (read : reveal A R n i t b w = some (v,x)) :
    (R.protocol A.copies.protocol).verify n t b w = true ∧
    ∃ u key seed digest mask, A.copies.copyWitness n w i = some u ∧
      ((A.setup n).copyCode (localCode A n i)).decode (localWire A n i t) u =
        some (.branch1 v key seed x digest mask) := by
  unfold reveal at read
  cases hv : (R.protocol A.copies.protocol).verify n t b w with
  | false => simp [hv] at read
  | true =>
    refine ⟨rfl,?_⟩
    cases hu : A.copies.copyWitness n w i with
    | none => simp [hv,hu] at read
    | some u =>
      cases hc : ((A.setup n).copyCode (localCode A n i)).decode (localWire A n i t) u with
      | none => simp [hv,hu,hc] at read
      | some c =>
        cases c with
        | branch1 bit key seed y digest mask =>
          obtain ⟨rfl,rfl⟩ : bit = v ∧ y = x := by simpa [hv,hu,hc] using read
          exact ⟨u,_,_,_,_,rfl,hc⟩
        | branch2 => simp [hv,hu,hc] at read

theorem reveal_complete (normal : A.normal n = true) {t : Transcript} {b : Bool} {w : Message}
    (valid : (R.protocol A.copies.protocol).verify n t b w = true)
    {head : CopySetup.Header (A.inputPred n) (A.setup n).keyWidth}
    (header : (A.setup n).parseHeader (r₁ := A.firstRounds n) (localWire A n i t) = some head)
    (first : head.second = false) : ∃ v x, reveal A R n i t b w = some (v,x) := by
  have raw := (Bool.and_eq_true_iff.mp valid).2
  obtain ⟨u,c,hu,hc,_,_⟩ := A.copies.verified_copy n normal t b w raw i
  change ((A.setup n).copyCode (localCode A n i)).decode (localWire A n i t) u = some c at hc
  cases c with
  | branch1 v key seed x digest mask => exact ⟨v,x,by simp [reveal,valid,hu,hc]; rfl⟩
  | branch2 v key x i₁ i₂ p₁ p₂ digest tr =>
    obtain ⟨r,hr,_⟩ := ((A.setup n).decoded_branch2 _ hc).1
    simp [CopySetup.recordedFirst,header,first] at hr

theorem public_equations {t : Transcript} {b : Bool} {w : Message} {v : Bool} {x : X A n}
    (read : reveal A R n i t b w = some (v,x))
    {head : CopySetup.Header (A.inputPred n) (A.setup n).keyWidth}
    (header : (A.setup n).parseHeader (r₁ := A.firstRounds n) (localWire A n i t) = some head)
    {g : Bits (A.setup n).seedWidth} {mask : Bool}
    (masked : (A.setup n).recordedBranch1Mask (r₁ := A.firstRounds n) (localWire A n i t) = some (g,mask)) :
    (A.primitives n).targetHash (List.ofFn head.key) (List.ofFn x) = head.hash ∧
      xor mask ((A.primitives n).bitHash (List.ofFn g) (List.ofFn x)) = v := by
  obtain ⟨_,_,_,_,_,_,_,decoded⟩ := reveals_valid read
  obtain ⟨hd,s,hdEq,_,hk,hy,hm,hs,hash,bit⟩ := (A.setup n).decoded_branch1 _ decoded
  have he := Option.some.inj (hdEq.symm.trans header)
  subst hd
  have se := Option.some.inj (hm.symm.trans masked)
  cases se
  subst_vars
  refine ⟨hash,?_⟩
  cases v <;> cases e : (A.primitives n).bitHash _ _ <;> simp_all

end Wire

section Quantum
variable {X : Type} {dim : ℕ} (label : Fin dim → Option (Bool × X))
private def keeps (b : Bool) (j : Fin dim) := (label j).any (fun z => z.1 == b)
private theorem distinct (j : Fin dim) (b : Bool) (h : keeps label b j = true) : keeps label (!b) j = false := by
  cases eq : label j with
  | none => simp [keeps,eq] at h
  | some z => obtain ⟨c,x⟩ := z; cases c <;> cases b <;> simp_all [keeps]

def history (accept : Submodule ℂ (OpeningSpace dim)) (ψ : OpeningSpace dim) : ReflectedHistory where
  dim := dim
  accept := accept
  valid b := coordinateSupport (keeps label b)
  disjointBits := coordinate_orthogonal _ _ (fun j => distinct label j true)
  state b := WithLp.toLp 2 (fun j => if keeps label b j then ψ j else 0)
  validState b j neg := by simp [neg]

theorem history_mass (accept : Submodule ℂ (OpeningSpace dim)) (ψ : OpeningSpace dim) :
    (history label accept ψ).alpha = ∑ j, if (label j).isSome then ‖ψ j‖^2 else 0 := by
  rw [ReflectedHistory.alpha, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases e : label j with
  | none => simp [history,keeps,e]
  | some z => rcases z with ⟨b,x⟩; cases b <;> simp [history,keeps,e]

theorem normalized (accept : Submodule ℂ (OpeningSpace dim)) (ψ : OpeningSpace dim) (sub : ‖ψ‖^2 ≤ 1) :
    (history label accept ψ).alpha ≤ 1 := by
  rw [history_mass]
  rw [EuclideanSpace.norm_sq_eq] at sub
  refine (Finset.sum_le_sum fun j _ => ?_).trans sub
  split <;> first | exact le_rfl | exact sq_nonneg _

end Quantum

section Readout
variable (A : Schedule) (R : PublicStop.Rule) (n : ℕ) (i : Fin (A.copies.count n))
  (t : Transcript) {dim : ℕ} (bit : Fin dim → Bool) (word : Fin dim → Message)
  (E : Submodule ℂ (OpeningSpace dim)) (ψ : OpeningSpace dim)
private abbrev label := fun j => reveal A R n i t (bit j) (word j)
variable (head : CopySetup.Header (A.inputPred n) (A.setup n).keyWidth)
  (hdr : (A.setup n).parseHeader (r₁ := A.firstRounds n) (localWire A n i t) = some head)
  (seed : Bits (A.setup n).seedWidth) (mask : Bool)
  (packet : (A.setup n).recordedBranch1Mask (r₁ := A.firstRounds n) (localWire A n i t) = some (seed,mask))

include hdr in
/-- On a completed branch-one transcript the two valid sectors retain exactly
the mass of all basis openings accepted by the stopped global verifier. -/
theorem mass_verified (live : A.normal n = true) (first : head.second = false) :
    (history (label A R n i t bit word) E ψ).alpha =
      ∑ j, if (R.protocol A.copies.protocol).verify n t (bit j) (word j) then ‖ψ j‖^2 else 0 := by
  rw [history_mass]
  apply Finset.sum_congr rfl
  intro j _
  cases ok : (R.protocol A.copies.protocol).verify n t (bit j) (word j) with
  | true =>
    obtain ⟨b,x,yes⟩ := reveal_complete live ok hdr first
    simp [label,yes]
  | false => simp [label,reveal,ok]

/-- Read the revealed string from the final accepted register. The hash and
bit tests of this compiler row are consequences of the wire verifier. -/
def firstReadout (sub : ‖ψ‖^2 ≤ 1) : Readout (fun x : X A n =>
    (A.primitives n).targetHash (List.ofFn head.key) (List.ofFn x)) where
  history := history (label A R n i t bit word) E ψ
  normalized := normalized _ E ψ sub
  first := !head.second
  digest := head.hash
  bit x := xor mask ((A.primitives n).bitHash (List.ofFn seed) (List.ofFn x))
  string j := (label A R n i t bit word j).map Prod.snd
  checked := by
    intro _ b v mem j nonzero
    have yes : keeps (label A R n i t bit word) b j = true := by
      by_contra no
      exact nonzero (mem j (Bool.eq_false_iff.mpr no))
    cases eq : label A R n i t bit word j with
    | none => simp [keeps,eq] at yes
    | some pair =>
      obtain ⟨c,x⟩ := pair
      have same : c = b := by simpa [keeps,eq] using yes
      subst c
      exact ⟨x,rfl,public_equations eq hdr packet⟩

end Readout

section Native
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
  {n : ℕ} (positive : 1 ≤ n)
private abbrev A := ProtocolGrid.schedule K f
private def bitCast {u v : ℕ} (h : u = v) : Bits u ≃ Bits v := Equiv.cast (congrArg Bits h)
private theorem castWord {u v : ℕ} (h : u = v) (x : Bits u) : List.ofFn (bitCast h x) = List.ofFn x := by subst v; rfl

/-- Translate a serialized accepted opening to the native challenge key and
native target space without changing the reflected history or readout basis. -/
def nativeReadout (R : PublicStop.Rule) (i : Fin ((A K f).copies.count n)) (t : Transcript)
    {dim : ℕ} (bit : Fin dim → Bool) (w : Fin dim → Message) (E : Submodule ℂ (OpeningSpace dim))
    (ψ : OpeningSpace dim) (sub : ‖ψ‖^2 ≤ 1)
    (head : CopySetup.Header ((A K f).inputPred n) ((A K f).setup n).keyWidth)
    (hdr : ((A K f).setup n).parseHeader (r₁ := (A K f).firstRounds n) (localWire (A K f) n i t) = some head)
    (g : Bits ((A K f).setup n).seedWidth) (mask : Bool)
    (packet : ((A K f).setup n).recordedBranch1Mask (r₁ := (A K f).firstRounds n) (localWire (A K f) n i t) = some (g,mask)) :
    Readout (F.targetHashGame.hash n (K.read n (bitCast (ProtocolGrid.keyWidth K f n) head.key))) := by
  let B := firstReadout (A K f) R n i t bit w E ψ head hdr g mask packet sub
  let e := bitCast (ProtocolGrid.inputWidth K f n positive)
  let key := bitCast (ProtocolGrid.keyWidth K f n) head.key
  have hash (x : X (A K f) n) : ((A K f).primitives n).targetHash (List.ofFn head.key) (List.ofFn x) =
      F.targetHashGame.hash n (K.read n key) (e x) := by
    rw [ProtocolGrid.targetWire, ← castWord (ProtocolGrid.keyWidth K f n) head.key, ← castWord (ProtocolGrid.inputWidth K f n positive) x]
    exact K.target_native n key (e x)
  exact {
    history := B.history
    normalized := B.normalized
    first := B.first
    digest := B.digest
    bit := fun x => B.bit (e.symm x)
    string := fun j => (B.string j).map e
    checked := by
      intro first b v mem j nz
      obtain ⟨x,eq,hashed,opened⟩ := B.checked first b v mem j nz
      exact ⟨e x,by rw [eq]; rfl,(hash x).symm.trans hashed,by simpa using opened⟩ }

/-- On a matching target named before this key, the actual basis measurement
succeeds in the native collision test with at least the reflected transition mass. -/
theorem native_collision (R : PublicStop.Rule) (i : Fin ((A K f).copies.count n)) (t : Transcript)
    {dim : ℕ} (bit : Fin dim → Bool) (w : Fin dim → Message) (E : Submodule ℂ (OpeningSpace dim))
    (ψ : OpeningSpace dim) (sub : ‖ψ‖^2 ≤ 1)
    (head : CopySetup.Header ((A K f).inputPred n) ((A K f).setup n).keyWidth)
    (hdr : ((A K f).setup n).parseHeader (r₁ := (A K f).firstRounds n) (localWire (A K f) n i t) = some head)
    (g : Bits ((A K f).setup n).seedWidth) (mask : Bool)
    (packet : ((A K f).setup n).recordedBranch1Mask (r₁ := (A K f).firstRounds n) (localWire (A K f) n i t) = some (g,mask))
    (first : head.second = false) (a : Bits (F.width n))
    (matching : F.shiftedHash n (K.read n (bitCast (ProtocolGrid.keyWidth K f n) head.key)) a = head.hash) :
    let k := K.read n (bitCast (ProtocolGrid.keyWidth K f n) head.key)
    let B := nativeReadout K f positive R i t bit w E ψ sub head hdr g mask packet
    B.history.transition ≤ ((B.read a).map (accepts (F.shiftedHash n k) a) true).toReal := by
  let B := nativeReadout K f positive R i t bit w E ψ sub head hdr g mask packet
  have phase : B.first = true := by change (!head.second) = true; simp [first]
  have h := B.transition_le_read a phase matching
  refine h.trans_eq ?_
  rw [← SourceRepairCost.expectation_map]
  let μ := (B.read a).map (accepts (F.shiftedHash n (K.read n (bitCast (ProtocolGrid.keyWidth K f n) head.key))) a)
  change SourceRepairCost.expectation μ (fun b => if b then 1 else 0) = (μ true).toReal
  rw [SourceRepairCost.expectation, Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false, mul_one, mul_zero, add_zero]

end Native
end
end OwfCommit.CompilerReadout
