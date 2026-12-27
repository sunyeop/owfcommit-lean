import OwfCommit.Trees.ProtocolGrid
import OwfCommit.Binding.CompilerStopping

/-! The indexed base hash publishes its uniform index together with the shift.
This gives the post-key compiler the exact bytes to inject in the selected copy. -/
namespace OwfCommit.PublicHashKey
open ProtocolGrid NativeTargetHash NativeTape TwoPhaseCommitment
open scoped Classical
noncomputable section

/-- The classical public index of the base family, in both directions.
For a family indexed directly by bit strings the equivalence is the identity. -/
structure Index (F : Family) where
  length : ℕ → ℕ
  index : (n : ℕ) → Bits (length n) ≃ F.Key n
  uniform : ∀ n, (PMF.uniformOfFintype (Bits (length n))).map (index n) = F.keygen n

namespace Index
variable {F : Family} (I : Index F)

abbrev Keys (F : Family) (n : ℕ) := F.Key n × Bits (F.input n)
abbrev keys (F : Family) (n : ℕ) : PMF (Keys F n) := F.targetHashGame.keygen n

def encoding (n : ℕ) : Bits (I.length n + F.input n) ≃ Keys F n :=
  (splitTape _ _).trans (Equiv.prodCongr (I.index n) (Equiv.refl _))

/-- Counting the public challenge keys for the finite compiler experiment. -/
@[instance_reducible] def finiteKeys (n : ℕ) : Fintype (F.targetHashGame.Key n) :=
  Fintype.ofEquiv (Bits (I.length n + F.input n)) (I.encoding n)

def wire : KeyWire F where
  width n := I.length n + F.input n
  read n := I.encoding n
  law n := by
    let base := (Reader.bits (I.length n)).map (I.index n)
    have h := Reader.law_pair base (Reader.bits (F.input n))
    change (Reader.pair base (Reader.bits (F.input n))).law = _
    rw [h]
    simp only [base,Reader.law_map,Reader.law_bits,I.uniform]
    rfl

/-- Concatenate the supplied public index and supplied shift. -/
def send (n : ℕ) : Keys F n → Bits (I.wire.width n) :=
  (I.encoding n).symm

theorem send_split (n : ℕ) (k : Keys F n) :
    splitTape (I.length n) (F.input n) (I.send n k) = ((I.index n).symm k.1,k.2) :=
  (splitTape _ _).apply_symm_apply _

@[simp] theorem read_send (n : ℕ) (k : Keys F n) :
    I.wire.read n (I.send n k) = k := (I.encoding n).apply_symm_apply k

@[simp] theorem send_read (n : ℕ) (u : Bits (I.wire.width n)) :
    I.send n (I.wire.read n u) = u := (I.encoding n).symm_apply_apply u

private theorem key_law (n : ℕ) : (PMF.uniformOfFintype (Bits (I.wire.width n))).map (I.wire.read n) = keys F n := I.wire.law n

theorem send_law (n : ℕ) : (keys F n).map (I.send n) =
    PMF.uniformOfFintype (Bits (I.wire.width n)) := by
  rw [← I.key_law n,PMF.map_comp]
  rw [show I.send n ∘ I.wire.read n = id from funext (I.send_read n), PMF.map_id]

/-- Replacing the honest wire by the supplied challenge preserves the joint
law, including the key used by the external test and all effects of its bits
on the subsequent attack. The target and retained memory may be correlated. -/
theorem replay {M O : Type} (n : ℕ) (stage₁ : PMF (Bits (F.width n) × M))
    (afterKey : Bits (F.width n) → M → Bits (I.wire.width n) → PMF O) :
    (stage₁.bind fun am => (keys F n).bind fun k =>
      (afterKey am.1 am.2 (I.send n k)).map (k,·)) =
    (stage₁.bind fun am => (PMF.uniformOfFintype (Bits (I.wire.width n))).bind fun u =>
      (afterKey am.1 am.2 u).map (I.wire.read n u,·)) := by
  rw [← I.key_law n]
  simp only [PMF.bind_map,Function.comp_def,I.send_read]

/-- Exact two-stage collision experiment for an arbitrary physical wire continuation. -/
theorem collision {M : Type} (n : ℕ) (stage₁ : PMF (Bits (F.width n) × M))
    (respond : Bits (F.width n) → M → Bits (I.wire.width n) → PMF (Option (Bits (F.width n)))) :
    (stage₁.bind fun am => (keys F n).bind fun k =>
      (respond am.1 am.2 (I.send n k)).map (CompilerTarget.accepts (F.shiftedHash n k) am.1)) =
    (stage₁.bind fun am => (PMF.uniformOfFintype (Bits (I.wire.width n))).bind fun u =>
      (respond am.1 am.2 u).map (CompilerTarget.accepts (F.shiftedHash n (I.wire.read n u)) am.1)) := by
  rw [← I.key_law n]
  simp only [PMF.bind_map,Function.comp_def,I.send_read]

section Program
open CompilerTarget
variable {n C W : ℕ}

/-- A compiler whose physical continuation consumes the receiver's serialized
bits. The independent challenge in the native game is injected at that point. -/
def program (P : Program (fun u x => F.shiftedHash n (I.wire.read n u) x) C W) :
    Program (F.shiftedHash n) C W where
  prefixes := P.prefixes
  suffixes := P.suffixes
  prefixLaw := P.prefixLaw
  list := P.list
  dummy := P.dummy
  continuation i c k := P.continuation i c (I.send n k)
  row i c k j := by simpa only [I.read_send] using P.row i c (I.send n k) j

variable (P : Program (fun u x => F.shiftedHash n (I.wire.read n u) x) C W)

private theorem row_eq (i : Fin C) (c : Fin P.prefixes) (u : Bits (I.wire.width n)) (j : Fin P.suffixes) :
    (I.program P).row i c (I.wire.read n u) j = P.row i c u j := by
  change cast _ (P.row i c (I.send n (I.wire.read n u)) j) = _
  apply eq_of_heq
  refine (cast_heq _ _).trans ?_
  have move (v w : Bits (I.wire.width n)) (e : v = w) : HEq (P.row i c v j) (P.row i c w j) := by
    subst w
    rfl
  exact move _ _ (I.send_read n u)

theorem second_eq (u : Bits (I.wire.width n)) (a : Bits (F.width n)) (m : P.Memory) :
    (I.program P).second (I.wire.read n u) a m = P.second u a m := by
  unfold Program.second
  change (P.continuation m.1 m.2.1 (I.send n (I.wire.read n u))).bind _ = _
  rw [I.send_read]
  congr 1
  funext j
  unfold Program.respond
  rw [I.row_eq P m.1 m.2.1 u j]
  rfl

theorem compiler_game [NeZero C] [NeZero W] :
    (I.program P).game (keys F n) = P.game (PMF.uniformOfFintype (Bits (I.wire.width n))) := by
  unfold Program.game
  rw [← I.key_law n]
  simp only [PMF.bind_map,Function.comp_def]
  change P.first.bind _ = P.first.bind _
  congr 1
  funext am
  congr 1
  funext u
  rw [I.second_eq P u am.1 am.2]

/-- The native game executes the same compiler if its attack implements the
serialized stage-one preparation and the selected continuation on reachable
prefixes. No inverse of the public key generation algorithm is required. -/
def stages [NeZero C] [NeZero W] {A : F.Attack}
    (save : P.Memory → F.Memory A n)
    (first : F.first A n = P.first.map (fun am => (NativeTargetHash.pack.symm am.1,save am.2)))
    (response : ∀ u (m : P.Memory), m.2.1 ∈ (P.prefixLaw m.1).support →
      let key := I.wire.read n u
      F.second A n key.1 key.2 (NativeTargetHash.pack.symm (P.target m)) (save m) =
        (P.second u (P.target m) m).map (Option.map NativeTargetHash.pack.symm)) :
    Stages F.targetHashGame A n C W (I.program P) := by
  apply Stages.ofNative save first
  intro k shift m _ reachable
  let u := I.send n (k,shift)
  have eq : I.wire.read n u = (k,shift) := I.read_send n _
  have supported := ((I.program P).mem_support_first_iff.mp reachable).2
  have real := response u m supported
  change F.second A n (I.wire.read n u).1 (I.wire.read n u).2 _ _ = _ at real
  rw [eq] at real
  have same := I.second_eq P u (P.target m) m
  rw [eq] at same
  exact real.trans (congrArg (PMF.map (Option.map NativeTargetHash.pack.symm)) same.symm)

end Program
end Index
end
end OwfCommit.PublicHashKey
