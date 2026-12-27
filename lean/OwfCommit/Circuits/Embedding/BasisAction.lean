import OwfCommit.Circuits.Embedding.BasisLayout

/-!
# Clean action of a fixed gate list on a quantum input register

We place an XOR computation after the data, run the selector bank on
the data and its computed mask, and apply the same XOR computation again.
The input is retained and every other auxiliary wire returns to zero.
All statements concern matrix columns, including their relative phases.
-/
namespace OwfCommit.CircuitBasis

open Matrix SimulatorCost
open UniformWordMachine (Machine)
open StackProgramCompose (Outputs)
open UniformInverter (inputWord)
open ReversibleOWF (registers compileAtWidth qubits)
open VerifierInputWalk (Steps)
open GateStream (rawStep)
open CoherentSimulationPlace (Sync finish)
open CoherentSimulationPad (zeros)
open CoherentSimulationShape (zeroes zeroes_len of_zero zeroes_add bits of_bits)
open CoherentSimulationScatter (desc desc_at put aligned transfer run_put)
open GateStreamCodeLayer (sizeOfBank layer)
open GateStreamCodeMask (tape)
open GateStreamCodeLaw (program stored execution)
open FiniteGateSet (basis)
open CHVStartupWirePadding (pairBasis pairBasis_apply)
open AdaptiveInstructionLayer (sector)
open ProverResponseLaw (insert)
open RewindCircuit (extend extend_mul extend_adjoint)
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open private OwfCommit.NativeResponseSectors.multiply_insert from OwfCommit.Extraction.NativeResponseSectors
open private OwfCommit.AdaptiveInstructionLayer.coord_at from OwfCommit.Circuits.AdaptiveControl.AdaptiveInstructionLayer
open private OwfCommit.NPLocalResponse.insert_comp from OwfCommit.Arguments.Provers.LocalResponse

variable (M : Machine) (q m t : ℕ) (x : Bits m)

private def state (z : Bits (sizeOfBank q t)) :=
  List.ofFn x ++ zeroes (work M m) ++ List.ofFn z ++ [false,false]

private theorem state_len (z : Bits (sizeOfBank q t)) :
    (state M q m t x z).length = m + extra M q m t := by
  simp only [state,List.length_append,List.length_ofFn,zeroes_len,List.length_cons,
    List.length_nil,extra]
  omega

/-- A column with clean work qubits and an arbitrary selector mask. -/
private def loaded (z : Bits (sizeOfBank q t)) :
    Fin (2^q) ↪ Fin (2^width M q m t) where
  toFun i := pairBasis q (m+extra M q m t)
    (i,basis _ (bits (m+extra M q m t) (state M q m t x z)))
  inj' _ _ eq := congrArg Prod.fst ((pairBasis _ _).injective eq)

private theorem unloaded :
    loaded M q m t x (zeros _) = input q (extra M q m t) x := by
  have same : bits (m+extra M q m t) (state M q m t x (zeros _)) =
      Fin.append x (zeros (extra M q m t)) := by
    apply List.ofFn_injective
    rw [of_bits (state_len M q m t x _),List.ofFn_fin_append,state,of_zero,of_zero,
      extra,zeroes_add,zeroes_add]
    simp only [List.append_assoc]
    rfl
  ext i : 1
  exact congrArg (fun u : Bits (m+extra M q m t) =>
    pairBasis q (m+extra M q m t) (i,basis _ u)) same

private theorem loaded_desc (z : Bits (sizeOfBank q t)) (i : Fin (2^q)) :
    desc (loaded M q m t x z i) = desc i ++ state M q m t x z := by
  simp only [loaded,Function.Embedding.coeFn_mk,pairBasis_apply,Equiv.symm_apply_apply,
    desc_at,List.ofFn_fin_append,of_bits (state_len M q m t x z)]
  rfl

private theorem compute_sync (z y : Bits (sizeOfBank q t)) (i : Fin (2^q)) :
    Sync (computeMap M q m t)
      (List.ofFn (registers M m (sizeOfBank q t) x z))
      (List.ofFn (registers M m (sizeOfBank q t) x y))
      (desc (loaded M q m t x z i)) (desc (loaded M q m t x y i)) := by
  have e := ((finish [false]).part (n := qubits M m (sizeOfBank q t))
    (List.ofFn (registers M m (sizeOfBank q t) x z))
    (List.ofFn (registers M m (sizeOfBank q t) x y))
    List.length_ofFn List.length_ofFn).gap (n := q) (desc i) List.length_ofFn
  simp only [loaded_desc,computeMap,CoherentSimulationCompute.asList,state,work,
    List.append_assoc,List.append_nil,List.cons_append,List.nil_append] at e ⊢
  exact e

private theorem toggle (z y : Bits (sizeOfBank q t))
    (out : Outputs M m (inputWord m x) (List.ofFn y)) :
    run (compute M q m t) * insert (loaded M q m t x z) =
      insert (loaded M q m t x (fun j => Bool.xor (z j) (y j))) := by
  ext b i : 1
  rw [OwfCommit.NativeResponseSectors.multiply_insert]
  exact transfer (compute_sync M q m t x z (fun j => Bool.xor (z j) (y j)) i)
    (compute_width M q m t) (compute_span M q m t) _ (CoherentSimulationCompute.decoded M x y out z) b

private theorem write_mask (y : Bits (sizeOfBank q t))
    (out : Outputs M m (inputWord m x) (List.ofFn y)) :
    run (compute M q m t) * insert (input q (extra M q m t) x) =
      insert (loaded M q m t x y) := by
  rw [← unloaded M q m t x,toggle M q m t x _ y out]
  simp only [zeros,Bool.false_xor]

private theorem erase_mask (y : Bits (sizeOfBank q t))
    (out : Outputs M m (inputWord m x) (List.ofFn y)) :
    run (compute M q m t) * insert (loaded M q m t x y) =
      insert (input q (extra M q m t) x) := by
  rw [toggle M q m t x _ y out,← unloaded M q m t x]
  simp only [Bool.xor_self]
  rfl

private theorem local_desc (z : Bits (sizeOfBank q t)) (i : Fin (2^q)) :
    desc (sector q z i) = desc i ++ List.ofFn z ++ [false,false] := by
  obtain ⟨u,rfl⟩ := (basis q).surjective i
  have clean : OpeningNativeControl.bits false (Fin.append u z) =
      Fin.append (Fin.append u z) (zeros 2) := by
    funext j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · rw [Fin.append_left]
      exact OpeningNativeControl.bits_data _ _ _
    · rw [Fin.append_right]
      simp [OpeningNativeControl.bits,zeros]
  rw [sector,OwfCommit.AdaptiveInstructionLayer.coord_at,clean,desc_at,desc_at,
    List.ofFn_fin_append,List.ofFn_fin_append]
  rfl

private theorem switch_sync (z : Bits (sizeOfBank q t)) (i j : Fin (2^q)) :
    Sync (switchMap M q m t) (desc (sector q z i)) (desc (sector q z j))
      (desc (loaded M q m t x z i)) (desc (loaded M q m t x z j)) := by
  let tail := List.ofFn z ++ [false,false]
  let gap := List.ofFn x ++ zeroes (work M m)
  have len : tail.length = sizeOfBank q t + 2 := by simp [tail]
  have skip : gap.length = m + work M m := by simp [gap]
  have e := (((finish []).part tail tail len len).gap gap skip).part
    (n := q) (desc i) (desc j) List.length_ofFn List.length_ofFn
  simp only [switchMap,local_desc,loaded_desc,state,tail,gap,List.append_assoc,List.append_nil] at e ⊢
  exact e

private theorem embedding (z : Bits (sizeOfBank q t)) :
    ∃ E : Fin (2^(q+sizeOfBank q t+2)) ↪ Fin (2^width M q m t),
      (sector q z).trans E = loaded M q m t x z ∧
      run (execute M q m t) * insert E = insert E * run (layer q t) := by
  let base := loaded M q m t x z 0
  let f := switchMap M q m t
  let e := switch_width M q m t
  let g := switch_span M q m t
  refine ⟨put f e g base,?_,run_put f e g base (layer q t)⟩
  ext j : 1
  exact (aligned (switch_sync M q m t x z 0 j) e g).2

private theorem switch_word (w : Steps q) (room : w.length ≤ t) :
    let z := program q t (w.map rawStep)
    run (execute M q m t) * insert (loaded M q m t x z) =
      insert (loaded M q m t x z) * run w := by
  dsimp only
  obtain ⟨E,eq,law⟩ := embedding M q m t x (program q t (w.map rawStep))
  rw [← eq,← OwfCommit.NPLocalResponse.insert_comp,← Matrix.mul_assoc,law,
    Matrix.mul_assoc,execution w t room,← Matrix.mul_assoc]

/-- The same physical word works for every basis input. It acts by the
requested unitary on arbitrary data columns and erases the selector. -/
theorem action (w : Steps q) (room : w.length ≤ t)
    (out : Outputs M m (inputWord m x) (tape q t (w.map rawStep))) :
    run (fixed M q m t) * insert (input q (extra M q m t) x) =
      insert (input q (extra M q m t) x) * run w := by
  let z := program q t (w.map rawStep)
  have output : Outputs M m (inputWord m x) (List.ofFn z) := by
    rw [show List.ofFn z = _ from stored q t (w.map rawStep)]
    exact out
  rw [fixed,run_append,run_append,Matrix.mul_assoc,Matrix.mul_assoc,
    write_mask M q m t x z output,switch_word M q m t x w room,← Matrix.mul_assoc,
    erase_mask M q m t x z output]

private theorem cross_lift {d e : ℕ} {V : Operator e} {U W : Operator d}
    {E F : RewindCircuit.Rect d e}
    (left : V * E = E * U) (right : V * F = F * W) (r : ℕ) (ρ : Operator (d*r)) :
    extend r V * (extend r E * ρ * (extend r F)ᴴ) * (extend r V)ᴴ =
      extend r E * (extend r U * ρ * (extend r W)ᴴ) * (extend r F)ᴴ := by
  calc
    _ = extend r (V * E) * ρ * (extend r (V * F))ᴴ := by
      simp only [extend_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by
      rw [left,right]
      simp only [extend_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]

/-- Place a data-reference block between two clean basis-input sectors. -/
def inputBlock (y : Bits m) (r : ℕ) (ρ : Operator (2^q*r)) :
    Operator (2^width M q m t*r) :=
  extend r (insert (input q (extra M q m t) x)) * ρ *
    (extend r (insert (input q (extra M q m t) y)))ᴴ

/-- Independent left and right input labels retain their coherence.
No positivity, normalization, or independence condition is needed for
the data-reference block. -/
theorem off_diagonal (y : Bits m) (w v : Steps q) (hw : w.length ≤ t) (hv : v.length ≤ t)
    (ox : Outputs M m (inputWord m x) (tape q t (w.map rawStep)))
    (oy : Outputs M m (inputWord m y) (tape q t (v.map rawStep)))
    (r : ℕ) (ρ : Operator (2^q*r)) :
    extend r (run (fixed M q m t)) * inputBlock M q m t x y r ρ *
      (extend r (run (fixed M q m t)))ᴴ =
    inputBlock M q m t x y r (extend r (run w) * ρ * (extend r (run v))ᴴ) :=
  cross_lift (action M q m t x w hw ox) (action M q m t y v hv oy) r ρ

/-- A whole superposition of basis inputs may be entangled with the
data and the external reference. The sum is a semantic decomposition.
The physical circuit is still the single word 'fixed M q m t'. -/
theorem coherent_action (W : Bits m → Steps q) (time : ∀ p, (W p).length ≤ t)
    (output : ∀ p, Outputs M m (inputWord m p) (tape q t ((W p).map rawStep)))
    (r : ℕ) (ρ : Bits m → Bits m → Operator (2^q*r)) :
    extend r (run (fixed M q m t)) *
      (∑ p, ∑ a, inputBlock M q m t p a r (ρ p a)) * (extend r (run (fixed M q m t)))ᴴ =
    ∑ p, ∑ a, inputBlock M q m t p a r
      (extend r (run (W p)) * ρ p a * (extend r (run (W a)))ᴴ) := by
  simp only [Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro a _
  exact off_diagonal M q m t p a _ _ (time p) (time a) (output p) (output a) r (ρ p a)

end
end OwfCommit.CircuitBasis
