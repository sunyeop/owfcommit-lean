import OwfCommit.CircuitTheorems

/-!
# Regression test for a full public input window

The identity circuit retains no private qubits. The two-bit request fills
the public window at size one. Measuring the seven public wires recovers
the encoded input with certainty. Reading the separate measurement tape
and replacing it with blanks therefore give different answers on a live
outcome, and different binary effects.
-/
namespace OwfCommit.FullReadoutBoundaryChecks

open Matrix ProverInstruments
open PrintedCircuit.Static (Family board board_uniform Readable appended appended_fit
  space sector port)
open PrintedCircuit.Static.Window (Box word frame_ok)
open AdaptiveSender (Input fits)
open CircuitDefer (Queries)
open CircuitFeedforward (poly_iff)
open CircuitBasis (publicFits)
open FrontierCircuit (operator operator_eq interpret)
open CircuitTMReverse (Uniform)
open CHVStartupWirePadding (pairBasis pairBasis_apply)
open FiniteGateSet (basis)
open WordAlgorithmCalc (Computes identity)
open WordAlgorithmRelease (literal)
open WordAlgorithmJoin (number digits)
open WordAlgorithmSlice (drop)
open NativeSenderOpening (readEffect)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 3200

def width : ℕ → ℕ := fun _ => 0

/-- The generator prints two zero widths and the empty list of gates. -/
def block : CircuitStandardControl.Block width where
  scratch := width
  gate _ := []
  uniform := Uniform.of_computes (literal publicFits [false,false,false])

def family := board block

private theorem readable :
    Readable family (Input.n (c := 0) (k := 0)) word (fun _ => 0)
      (fun _ h => List.ofFn h) := by
  let a := fun x : Input 0 0 => family.extra (word x).length 0
  let p := fun i : Queries a => i.1
  let j := fun i : Queries a => i.1.n
  have I := frame_ok 0 0
  have E : Computes Input.n word (digits a) :=
    space (board_uniform block) I.fits (number I.fits 0)
  have M := WordAlgorithmJoin.size I.fits E
  have A := appended_fit I.fits M
  have R := I.read a M
  have L := R.seq ((WordAlgorithmLength.length I.fits).restrict p)
  have H : Computes j (appended word a) (fun i => List.ofFn i.2) :=
    (drop A (identity _ _) L).output (fun _ => List.drop_left)
  exact (poly_iff A).mpr H

def box : Box width where
  coefficient := 0
  degree := 0
  width := Uniform.of_computes (literal publicFits [])
  circuit := family
  uniform := board_uniform block
  room _ := le_rfl
  out _ h := List.ofFn h
  reader := readable
  early _ _ := []
  classical := (poly_iff (fits 0 0)).mpr (literal (fits 0 0) [])

def request : box.Domain := ⟨1,[false,false],le_rfl⟩

theorem saturated : request.w.length = box.window request.n := rfl

theorem encoded : word request = [true,false,true,true,false,false,false] := rfl

def chosen : Fin (2^box.extra request) :=
  pairBasis 0 ((word request).length+0) (0,Family.seed (word request).get 0)

private theorem identity_sector {p l m : ℕ} (e : p+l = m) (b z : Fin (2^l)) :
    sector e (1 : Operator (2^m)) b z = if b = z then 1 else 0 := by
  subst m
  ext i j : 1
  by_cases h : b = z <;>
    simp [sector,port,Matrix.one_apply,-pairBasis_apply,(pairBasis p l).injective.eq_iff,h]

private theorem idle (n : ℕ) : operator (family.device n) = 1 := by
  change operator (interpret ([] : VerifierInputWalk.Steps (0+(n+0)))) = 1
  rw [operator_eq]
  rfl

theorem physical (b : Fin (2^box.extra request)) :
    box.circuit.K (word request).get (box.room request) b = if b = chosen then 1 else 0 := by
  have h : operator (box.circuit.device (word request).length) = 1 := idle _
  rw [Family.K,h]
  exact identity_sector _ _ _

private theorem recover (v : Message) :
    List.ofFn ((basis (0+(v.length+0))).symm
      (pairBasis 0 (v.length+0) (0,Family.seed v.get 0))) = v := by
  rw [pairBasis_apply,Equiv.symm_apply_apply,List.ofFn_fin_append,Family.seed,
    Equiv.symm_apply_apply,List.ofFn_fin_append,List.ofFn_get]
  simp

theorem actual_output :
    box.out request ((basis _).symm chosen) = word request :=
  recover (word request)

theorem clipped (h : Bits (box.extra request)) :
    (box.answer request h).headD false = false := by
  rw [Box.answer,ite_eq_right (Nat.not_lt.mpr saturated.ge)]
  rfl

theorem actual_head :
    (box.out request ((basis _).symm chosen)).headD false = true := by
  rw [actual_output,encoded]
  rfl

theorem distinct :
    box.out request ((basis _).symm chosen) ≠ box.answer request ((basis _).symm chosen) := by
  intro e
  have h := actual_head
  rw [e,clipped] at h
  cases h

def index : box.Outcome request := (box.call request).outcome chosen

theorem row (i : box.Outcome request) :
    box.row request i = if i = index then 1 else 0 := by
  obtain ⟨b,rfl⟩ := (box.call request).outcome.surjective i
  rw [Box.row_outcome,physical,index]
  by_cases h : b = chosen
  · rw [ite_eq_left h,ite_eq_left (congrArg (box.call request).outcome h)]
  · rw [ite_eq_right h,ite_eq_right ((box.call request).outcome.injective.ne h)]

/-- The differing observation has probability one in both experiments. -/
theorem certain (ρ : State 1) :
    (box.fullMove request).outcomeLaw ρ index = 1 ∧
      (box.move request).outcomeLaw ρ index = 1 := by
  have branch : (box.fullMove request).branch ρ index = ρ.density := by
    simp only [Action.branch,Box.fullMove,Finset.univ_unique,Finset.sum_singleton,row,
      ite_true,Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one]
  have mass : (box.fullMove request).outcomeLaw ρ index = 1 := by
    rw [Action.outcomeLaw,PMF.ofFintype_apply,Action.weight,branch,ρ.normalized]
    simp
  exact ⟨mass,mass⟩

/-- In the saturated request, the actual measured outcome is live and the
two observers return distinct messages on that very outcome. -/
theorem live_boundary :
    request.w.length = box.window request.n ∧
      box.circuit.K (word request).get (box.room request) chosen = 1 ∧
      0 < (box.fullMove request).outcomeLaw (SharedOpening.blankState 0) index ∧
      box.out request (box.label request index) ≠
        box.answer request (box.label request index) := by
  refine ⟨saturated,?_,?_,?_⟩
  · rw [physical,ite_eq_left rfl]
  · rw [(certain (SharedOpening.blankState 0)).1]
    exact zero_lt_one
  · rw [index,Box.label_outcome]
    exact distinct

private theorem full_kraus (i : box.Outcome request) :
    (box.fullTwo request).kraus true i = if i = index then 1 else 0 := by
  change (if (box.out request (box.label request i)).headD false = true
    then box.row request i else 0) = _
  by_cases same : i = index
  · subst i
    have h : (box.out request (box.label request index)).headD false = true := by
      rw [index,Box.label_outcome]
      exact actual_head
    rw [h,ite_eq_left rfl,row]
  · simp [row,same]

private theorem clipped_kraus (i : box.Outcome request) :
    (box.two request).kraus true i = 0 := by
  change (if (box.answer request (box.label request i)).headD false = true
    then box.row request i else 0) = _
  exact ite_eq_right fun h => by
    have e := clipped (box.label request i)
    cases e.symm.trans h

theorem effects :
    readEffect (box.fullTwo request) true = 1 ∧ readEffect (box.two request) true = 0 := by
  constructor
  · change (∑ i : box.Outcome request, ((box.fullTwo request).kraus true i)ᴴ *
      (box.fullTwo request).kraus true i) = 1
    rw [Finset.sum_eq_single_of_mem index (Finset.mem_univ _)]
    · simp [full_kraus]
    · intro i _ ne
      simp [full_kraus,ne]
  · simp [readEffect,clipped_kraus]

theorem different_tests : box.fullTwo request ≠ box.two request := by
  intro e
  have h := effects.1
  rw [e,effects.2] at h
  exact zero_ne_one h

/-- The first predicate accepts with certainty and the second never accepts. -/
theorem probabilities (ρ : State (2^width request.n)) :
    (readEffect (box.fullTwo request) true * ρ.density).trace = 1 ∧
      (readEffect (box.two request) true * ρ.density).trace = 0 := by
  simp [effects.1,effects.2,ρ.normalized]

end
end OwfCommit.FullReadoutBoundaryChecks
