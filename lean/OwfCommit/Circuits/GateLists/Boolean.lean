import OwfCommit.Arguments.Reduction.MachineNPEquivalence

/-!
# P-uniform word circuits over NAND

For each input length `n`, we take the disjoint union of one-output
circuits indexed by `i`, sharing the first `n` input wires. Only `n` and
`i` enter the descriptor generator. The variable bits enter on input
wires, followed by a single one and zero padding. The output uses the
same convention, so a word ending in zeros is recovered exactly.

The two translations use parallel evaluation of topologically ordered
NAND gates in one direction and a finite space-time grid in the other.
-/
namespace OwfCommit.CircuitBoolean

open StackProgramCode (Word)
open StackProgramUnary (ones)
open StackProgramCompose (Outputs)
open UniformWordMachine (Machine)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits number plus size)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmSlice (joinWords joinBound)
open WordAlgorithmPair (pack)
open WordAlgorithmLoop (Range)
open GateArithmeticTable (room source extended index)
open HonestImplementationBits (len)

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

/-- Unary input length and output position, separated by a zero. -/
def key (n i : ℕ) : Message := pack n (ones i)

@[simp] theorem key_length (n i : ℕ) : (key n i).length = n + (i+1) := by
  simp [key,ones]

/-- `CircuitNP.Circuit` is just a topologically ordered array of input,
constant and two-input NAND wires. The generation routines describe each
wire from the static key and the wire index. -/
structure Family where
  coefficient : ℕ
  degree : ℕ
  last : Message → ℕ
  net : ∀ x, CircuitNP.Circuit (last x)
  uniform : CircuitNP.Uniform last net
  inputs : ∀ n i, n < (net (key n i)).width

namespace Family

variable (B : Family)

def capacity (n : ℕ) := B.coefficient * (n+1)^B.degree

def output (w : Message) (i : ℕ) : Bool :=
  let x := key w.length i
  CircuitNP.accepts (B.net x) (CircuitNP.seed (B.last x) w)

def run (w : Message) : Message :=
  List.ofFn fun i : Fin (B.capacity w.length + 1) => B.output w i.val

theorem input_wires (w : Message) (i : ℕ) :
    let x := key w.length i
    (List.ofFn (CircuitNP.seed (B.last x) w)).take (B.net x).width =
      w ++ (true :: List.replicate ((B.net x).width-w.length-1) false) :=
  CircuitNP.seed_take w (B.inputs w.length i) ((B.net _).bound.trans (Nat.le_succ _))

theorem capacity_poly : Poly id B.capacity :=
  ⟨B.coefficient,B.degree,fun _ => le_rfl⟩

/-- Count all wires separately, even when they just copy a shared input. -/
def wireCount (n : ℕ) :=
  ∑ i : Fin (B.capacity n+1), (B.last (key n i.val)+1)

theorem polynomial : Poly id B.wireCount := by
  have small : Fits List.length (id : Message → Message) := self _
  obtain ⟨c,k,H⟩ := size small B.uniform.size
  have out := B.capacity_poly.add (const id 1)
  have keys := (self (id : ℕ → ℕ)).add out
  have per := ((const id c).mul ((keys.add (const id 1)).pow k)).add (const id 1)
  apply (out.mul per).mono
  intro n
  let a := c * (n + (B.capacity n+1) + 1)^k + 1
  have le (i : Fin (B.capacity n+1)) : B.last (key n i.val)+1 ≤ a := by
    have lt := i.isLt
    apply Nat.succ_le_succ
    apply (H _).trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [key_length]; omega) _)
  calc
    B.wireCount n ≤ ∑ _ : Fin (B.capacity n+1), a := Finset.sum_le_sum fun i _ => le i
    _ = _ := by simp [a]

variable {X : Type} {r n i : X → ℕ} {u w : X → Word}

theorem count (input : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun x => B.capacity (n x)+1) :=
  plus input (WordAlgorithmMul.fuel input N B.coefficient B.degree) (number input 1)

theorem one_bit (input : Fits r u) (W : Computes r u w) (I : Computes r u (digits i)) :
    Computes r u (fun p => [B.output (w p) (i p)]) := by
  let x := fun p => key (w p).length (i p)
  have K : Computes r u x := WordAlgorithmPair.mk input (len input W) I
  have last := K.seq ((B.uniform.size.restrict x).raise (fits_of_computes K input))
  have values := CircuitNP.uniform_assign B.uniform input K W
  exact WordAlgorithmBit.readBit (v := fun p => CircuitNP.assign (B.net (x p)) (w p))
    (i := fun p => Fin.last (B.last (x p))) input values last

/-- The finite evaluator loops over the output coordinates and computes
all wires from the preceding layer, retaining the last wire. -/
theorem computes : Computes List.length id B.run := by
  have fit : Fits List.length (id : Message → Message) := self _
  have N := B.count fit (WordAlgorithmLength.length fit)
  apply WordAlgorithmTable.bits fit N (g := fun w i => B.output w i.val)
  have F := room fit N
  exact B.one_bit F (WordAlgorithmPair.tail F) (index fit N)

end Family

/-- The last output one is a delimiter, not a data bit. There is a
delimiter even when the word and the polynomial capacity are empty. -/
def Uniform (f : Message → Message) : Prop :=
  ∃ B : Family, (∀ w, (f w).length ≤ B.capacity w.length) ∧
    ∀ w, B.run w = List.ofFn (CircuitNP.seed (B.capacity w.length) (f w))

variable {f : Message → Message}

theorem Uniform.computes (h : Uniform f) : Computes List.length id f := by
  obtain ⟨B,bound,correct⟩ := h
  have fit : Fits List.length (id : Message → Message) := self _
  apply (MachineNP.Prepare.decode fit B.computes).output
  intro w
  rw [correct]
  have decoded := CircuitNP.decode_seed (v := B.capacity w.length) (k := B.capacity w.length+1)
    (f w) (Nat.lt_succ_of_le (bound w)) le_rfl
  rwa [List.take_of_length_le (by rw [List.length_ofFn])] at decoded

private def bit (w : Message) (i : ℕ) : Bool :=
  w[i]?.getD (i == w.length)

/-- The transition system will simulate one fixed deterministic
transducer for all positions and input sizes. On each valid key the
position is obtained by subtracting the input length and delimiter. -/
private theorem bit_machine (h : Computes List.length id f) :
    ∃ M : Machine, ∀ x y : Message, Outputs M (x.length+y.length) (joinWords x y)
      [bit (f (CircuitNP.decode y)) (x.length - ((CircuitNP.decode y).length+1))] := by
  let r := fun p : Message × Message => p.1.length+p.2.length
  have L : Fits r Prod.fst := (self r).mono fun _ => Nat.le_add_right _ _
  have T : Fits r Prod.snd := (self r).mono fun _ => Nat.le_add_left _ _
  have F := joinBound L T
  obtain ⟨left,right⟩ := WordAlgorithmSlice.split F
  have word := MachineNP.Prepare.decode F right
  have result := word.seq ((h.restrict (fun p : Message × Message => CircuitNP.decode p.2)).raise
    (fits_of_computes word F))
  have idx := WordAlgorithmSub.minus F (len F left) (plus F (len F word) (number F 1))
  have emit := CircuitNP.AssignUniform.certificate F result idx
  obtain ⟨M,ok⟩ := WordAlgorithmRelease.machine emit (fits_of_computes emit F)
  exact ⟨M,fun x y => ok (x,y)⟩

/-- Unroll the finite transition table on a grid. The grid's input
columns vary only with the length/position key and the wire values.
No output value is supplied to the circuit generator. -/
theorem of_computes (h : Computes List.length id f) : Uniform f := by
  classical
  have fit : Fits List.length (id : Message → Message) := self _
  obtain ⟨c,k,bound⟩ := fits_of_computes h fit
  obtain ⟨M,ok⟩ := bit_machine h
  obtain ⟨α,fin,S,H⟩ := GridNP.simulation M.program
  let _ : Fintype α := fin
  let _ : Nonempty α := ⟨S.init none⟩
  have pos : 0 < Fintype.card α := Fintype.card_pos
  let e : α ≃ Fin (Fintype.card α - 1 + 1) :=
    (Fintype.equivFin α).trans (finCongr (by omega))
  let width := fun x : Message => x.length+1
  have W : Computes List.length id (digits width) :=
    plus fit (WordAlgorithmLength.length fit) (number fit 1)
  have clock : Computes List.length id (digits fun x => M.fuel (x.length + width x)) :=
    WordAlgorithmMul.fuel fit (plus fit (WordAlgorithmLength.length fit) W)
      M.coefficient M.degree
  obtain ⟨v,C,U,cw,result⟩ := GridNP.compile_grid S e (fun x => Nat.succ_pos x.length) W clock
  have room (n i : ℕ) : n < (C (key n i)).width := by
    rw [cw,key_length]
    omega
  let B : Family := ⟨c,k,v,C,U,room⟩
  refine ⟨B,bound,fun w => ?_⟩
  unfold Family.run
  apply congrArg List.ofFn
  funext i
  let x := key w.length i.val
  let y := (List.ofFn (CircuitNP.seed (v x) w)).take (width x)
  have wx : (C x).width = width x := cw x
  have le : width x ≤ v x := wx ▸ (C x).bound
  have yl : y.length = width x := by
    unfold y
    rw [List.length_take,List.length_ofFn,min_eq_left (by omega)]
  have yd : CircuitNP.decode y = w :=
    CircuitNP.decode_seed w (by rw [← wx]; exact room _ _) (le.trans (Nat.le_succ _))
  obtain ⟨⟨out,t⟩,ran,eq⟩ := ok x y
  change out = [bit (f (CircuitNP.decode y)) (x.length - ((CircuitNP.decode y).length+1))] at eq
  rw [yd,show x.length - (w.length + 1) = i.val by unfold x; rw [key_length]; omega] at eq
  subst out
  rw [yl] at ran
  change CircuitNP.accepts (C x) (CircuitNP.seed (v x) w) = bit (f w) i.val
  rw [result]
  exact H _ _ _ _ ran

theorem uniform_iff (f : Message → Message) :
    Uniform f ↔ Computes List.length id f := ⟨Uniform.computes,of_computes⟩

theorem machine_iff (f : Message → Message) : Uniform f ↔
    ∃ M : Machine, ∀ w : Message, Outputs M w.length w (f w) := by
  constructor
  · intro h
    have run := h.computes
    exact WordAlgorithmRelease.machine run (fits_of_computes run (self _))
  · rintro ⟨M,h⟩
    exact of_computes (WordAlgorithmInvoke.computes M (self _) (self _) h)

end OwfCommit.CircuitBoolean
