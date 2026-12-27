import OwfCommit.Recording.ResponseSampler.Law
import OwfCommit.Binding.Reduction.UniformCollisionBackend
import OwfCommit.OneWayness.Normalization.Input
import OwfCommit.Arguments.Permutations.PermutationDecoder

/-! The fixed-input response as a fair selector followed by one adaptive two-stage run. -/
namespace OwfCommit.ResponseSamplerTrial

open Filter NativeTargetHash
open PublicHashKey (Index)
open FairTapeMachine (Code append WidthCode)
open UniformInverter (backend)
open LengthPreservingHashRead (observe)
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open ResponseSamplerLaw
open UniformCollisionBackend (Length typedHash)
open ShiftedTargetHash (shift paddedSize Game)
open TwoPhaseCommitment (splitTape)
open NormalizationInput (split_append)
open PermutationDecoder (binary)
open private OwfCommit.ShiftedTargetHash.Game.realTrial
  OwfCommit.ShiftedTargetHash.Game.project from OwfCommit.Hashing.ShiftedTargetHash

variable {F : Family}

abbrev choice (F : Family) (n : ℕ) := Nat.clog 2 (F.copies n)
abbrev supplied (I : Index F) (n : ℕ) := input I n + choice F n
abbrev pairWidth (F : Family) (n : ℕ) := F.width n + F.width n

def block {m d : ℕ} (i : ℕ) (z : Bits (m*d)) : Bits d :=
  if h : i < m then pack.symm z ⟨i,h⟩ else fun _ => false

def split (I : Index F) (n : ℕ) (u : Bits (supplied I n)) :=
  let p := splitTape (input I n) (choice F n) u
  (splitTape (I.length n) (F.input n) p.1, (binary _ p.2).val)

def active (I : Index F) (n : ℕ) (u : Bits (supplied I n)) : Bool :=
  decide ((split I n u).2 < F.copies n)

/-- The challenge depends on the measured stage-one output, preserving its memory. -/
def assign (I : Index F) (n : ℕ) (u : Bits (supplied I n))
    (x : Bits (F.width n)) : Bits (input I n) :=
  let z := split I n u
  append z.1.1 (shift (block (m := F.copies n) z.2 x) z.1.2)

def finish (I : Index F) (n : ℕ) (u : Bits (supplied I n))
    (v : Bits (pairWidth F n)) : Bits (F.input n) :=
  let z := split I n u
  let p := splitTape (F.width n) (F.width n) v
  shift (block (m := F.copies n) z.2 p.2) (shift (block (m := F.copies n) z.2 p.1) z.1.2)

/-- The two stages share the live conditional state. The external observer
receives only the two measured classical outputs, or failure. -/
def joint {n : ℕ} (a : Length F n) (choose : Bits (F.width n) → Index.Keys F n) :
    PMF (Option (Bits (pairWidth F n))) :=
  (a.start.run a.initial).bind fun p =>
    ((a.respond (choose p.1.1) p.1.1 p.1.2).run p.2).map fun o =>
      o.1.map (append p.1.1)

def injected (I : Index F) {n : ℕ} (a : Length F n) (u : Bits (supplied I n)) :=
  joint a (fun x => I.wire.read n (assign I n u x))

def trial (I : Index F) {n : ℕ} (a : Length F n) (u : Bits (supplied I n)) :
    PMF (Option (Bits (F.input n))) :=
  if active I n u then (injected I a u).map (Option.map (finish I n u)) else PMF.pure none

theorem read_append (I : Index F) (n : ℕ) (key : Bits (I.length n)) (s : Bits (F.input n)) :
    I.wire.read n (append key s) = (I.index n key,s) := by
  change Equiv.prodCongr (I.index n) (Equiv.refl _) (splitTape _ _ (append key s)) = _
  rw [split_append]
  rfl

theorem split_input (I : Index F) (n : ℕ) (key : Bits (I.length n)) (y : Bits (F.input n))
    (t : Bits (choice F n)) :
    split I n (append (append key y) t) = ((key,y),(binary _ t).val) := by
  simp only [split,split_append]

variable {C : Type} (compile : C → UniformCollisionBackend.Attack F) (A : C)

theorem padded (I : Index F) (n : ℕ) (key : Bits (I.length n)) (y : Bits (F.input n))
    (t : Bits (choice F n)) :
    ((typedHash F compile).blockGame A n).reduce (binary _ t) y (I.index n key) =
      trial I (compile A n) (append (append key y) t) := by
  simp only [Game.reduce,trial,active,split_input,decide_eq_true_eq]
  by_cases h : (binary _ t).val < F.copies n
  · erw [dite_eq_left h,ite_eq_left h]
    simp only [OwfCommit.ShiftedTargetHash.Game.realTrial,Family.blockGame,typedHash,injected,joint,PMF.bind_map,
      PMF.map_bind,Function.comp_def,Equiv.apply_symm_apply,assign,split_input,read_append,
      block,dite_eq_left h,PMF.map_comp]
    congr 1
    funext p
    congr 1
    funext q
    obtain ⟨candidate,s⟩ := q
    cases candidate <;> simp only [OwfCommit.ShiftedTargetHash.Game.project,Option.map_none,Option.map_some,finish,
      split_append,split_input,block,dite_eq_left h]
  · erw [dite_eq_right h,ite_eq_right h]

theorem response (I : Index F) (n : ℕ) (key : Bits (I.length n)) (y : Bits (F.input n)) :
    (typedHash F compile).baseResponse A n (I.index n key) y =
      (PMF.uniformOfFintype (Bits (choice F n))).bind fun t =>
        trial I (compile A n) (append (append key y) t) := by
  unfold Family.baseResponse
  have law : (PMF.uniformOfFintype (Bits (choice F n))).map (binary _) =
      PMF.uniformOfFintype (Fin (paddedSize ((typedHash F compile).copies n))) :=
    PermutationDecoder.map_uniform (binary _)
  rw [← law,PMF.bind_map]
  congr 1
  funext t
  exact padded compile A I n key y t

end
end OwfCommit.ResponseSamplerTrial
