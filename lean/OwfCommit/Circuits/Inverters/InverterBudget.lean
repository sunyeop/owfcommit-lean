import OwfCommit.Circuits.Inverters.InverterBudgetWiring

/-!
# Worst-case cost of the whole generated circuit

A descriptor generator pays for writing the complete netlist, including
all its copies of the Boolean circuit. The execution cost charges each
NAND wire and each layer update, input preparation, output scanning, and
all quantum positions. The bounds are independent of the realized image
and random tape.
-/

namespace OwfCommit.CircuitInverterBudget

open CircuitInverter (Inverter Sized sized_iff Evaluated)
open CircuitGates (wiring wiring_length)
open CircuitSimulatorDriver (Decoder)
open CircuitSelector.Controls (work work_poly layer_bound)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits)
open WordAlgorithmFlush (fits_of_computes)
open UniformWordMachine (Machine)
open StackProgramCompose (Outputs)
open StackProgramUnary (ones)
open UniformInverter (inputWord)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2300

variable {n m : ℕ} {A : Inverter} {D : Decoder} {d : ℕ → ℕ}

/-- Include the public inputs, coin initialization, register preparation
and measurement, fixed output offsets, candidate and success flag, and
the full rectangular address scan. -/
def base (n m c q t f g : ℕ) :=
  publicSize n m + c + 2*q + (f+g) + (n+1) + t*(10*q^3)

namespace Board

variable (B : Board n m)

def arity := capacity n m B.coins B.qubits B.sweeps + 1

/-- Pay for a gate, each copy's input construction and scan, all wires,
layer updates and output bits including the delimiter. -/
def perSite :=
  1 + 2*B.arity + (B.nand.wireCount + (B.nand.capacity+1) +
    ∑ i, ((B.nand.net i).1 + 1)^2)

def cost :=
  base n m B.coins B.qubits B.sweeps B.read.flag B.read.first +
    B.sweeps * (wiring B.qubits).length * B.perSite

theorem cost_eq (y : Bits m) (z : Bits B.coins) :
    B.cost = base n m B.coins B.qubits B.sweeps B.read.flag B.read.first +
      (B.circuit y z).size * B.perSite := rfl

end Board

def arity (A : Inverter) (n m : ℕ) := capacity n m (A.coins n) (A.qubits n) (A.sweeps n) + 1

def charge (A : Inverter) (D : Decoder) (n m : ℕ) :=
  base n m (A.coins n) (A.qubits n) (A.sweeps n) A.layout.flag A.layout.first +
    A.sites n * (1 + 2*arity A n m + work D (arity A n m))

theorem per_site (A : Inverter) (D : Decoder) (n m : ℕ) :
    (board A D n m).perSite ≤ 1 + 2*arity A n m + work D (arity A n m) := by
  apply Nat.add_le_add_left
  refine le_trans ?_ (layer_bound D (arity A n m))
  apply Nat.add_le_add_right
  unfold Decoder.cost
  exact Nat.add_le_add_right (Nat.le_add_left _ _) _

theorem charge_bound (A : Inverter) (D : Decoder) (n m : ℕ) :
    (board A D n m).cost ≤ charge A D n m := by
  apply Nat.add_le_add_left
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_left _ ((wiring_length _).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) 3)))) (per_site A D n m)

theorem cost_poly_by (A : Inverter) (D : Decoder) {X : Type} {r n m : X → ℕ}
    (N : Poly r n) (M : Poly r m) : Poly r (fun x => charge A D (n x) (m x)) := by
  have C := A.coins_uniform.poly.compose (a := n) N
  have Q := A.qubits_uniform.poly.compose (a := n) N
  have T := A.sweeps_uniform.poly.compose (a := n) N
  have inputSize := N.add (M.add (const r 1))
  have scan := T.mul ((const r 10).mul (Q.pow 3))
  have init := ((((inputSize.add C).add ((const r 2).mul Q)).add
    (const r (A.layout.flag+A.layout.first))).add (N.add (const r 1))).add scan
  have wire := N.add ((M.add C).add (const r 1))
  have L : Poly r (fun x => arity A (n x) (m x)) :=
    (((T.add ((const r 2).mul wire)).add ((const r 3).mul Q)).add
      (const r 6)).add (const r 1)
  have sites := T.mul ((const r 10).mul ((Q.add (const r 1)).pow 3))
  exact init.add (sites.mul (((const r 1).add ((const r 2).mul L)).add (work_poly D L)))

theorem cost_poly (A : Inverter) (D : Decoder) (hd : Poly id d) :
    Poly id (fun n => charge A D n (d n)) :=
  cost_poly_by A D (self id) hd

/-- A single board for every possible public parameter and image width.
The cost includes the generator's entire worst-case clock. -/
structure Design (A : Inverter) where
  decoder : Decoder
  generator : Machine
  valid : Correct A decoder
  emits : Emits A decoder generator

theorem build (A : Inverter) : Nonempty (Design A) := by
  obtain ⟨D,H⟩ := correct A
  obtain ⟨M,E⟩ := generate A D
  exact ⟨⟨D,M,H,E⟩⟩

namespace Design

variable (T : Design A)

def budget (n m : ℕ) :=
  T.generator.fuel (publicSize n m) + charge A T.decoder n m

theorem generated (n m : ℕ) :
    ∃ o, T.generator.run (publicSize n m) (publicWord n m) = some o ∧
      o.output = (board A T.decoder n m).encode ∧
      (board A T.decoder n m).encode.length ≤ o.steps ∧
      o.steps + (board A T.decoder n m).cost ≤ T.budget n m := by
  obtain ⟨o,run,out⟩ := T.emits n m
  obtain ⟨len,spent⟩ := T.generator.run_bounds run
  exact ⟨o,run,out,out ▸ len,Nat.add_le_add spent (charge_bound A T.decoder n m)⟩

theorem polynomial (hd : Poly id d) : Poly id (fun n => T.budget n (d n)) :=
  (((self id).add (hd.add (const id 1))).fuel T.generator).add (cost_poly A T.decoder hd)

/-- One pair of constants works simultaneously for every public width.
No growth condition on a width function is required for this bound. -/
theorem all_sizes : ∃ c k : ℕ, ∀ n m, T.budget n m ≤ c*(publicSize n m+1)^k := by
  let r := fun x : ℕ × ℕ => publicSize x.1 x.2
  have N : Poly r Prod.fst := (self r).mono fun x => Nat.le_add_right _ _
  have M : Poly r Prod.snd := (self r).mono fun x =>
    (Nat.le_succ _).trans (Nat.le_add_left _ _)
  obtain ⟨c,k,b⟩ := ((self r).fuel T.generator).add (cost_poly_by A T.decoder N M)
  exact ⟨c,k,fun n m => b (n,m)⟩

theorem execute (y : Bits m) (z : Bits (A.coins n)) :
    (board A T.decoder n m).execute y z = A.execute (payload n y z) := T.valid.execute y z

theorem run (d : ℕ → ℕ) (n : ℕ) (y : Bits (d n)) :
    (board A T.decoder n (d n)).run y = A.run d n y := T.valid.law d n y

end Design

/-- On an all-zero well-formed input the evaluator must still write
exactly d(n) bits. This recovers the image width from unary n alone. -/
theorem sized_of_evaluated {f : FunctionFamily d} (h : Evaluated f) : Sized d := by
  obtain ⟨F,U,e⟩ := h
  have I : Fits (id : ℕ → ℕ) (digits id) := WordAlgorithmJoin.fit.mpr (self _)
  have N := identity id (digits id)
  let w := fun n : ℕ => inputWord n (fun _ : Fin n => false)
  have W : Computes id (digits id) w :=
    (GateArithmeticPacket.cat I (VerifierInputField.unary I N)
      (WordAlgorithmBit.uniformBits I N false)).output
      (fun n => by simp only [w,inputWord,List.ofFn_const,id_eq])
  have value := W.seq ((U.uniform.computes.restrict w).raise (fits_of_computes W I))
  apply (sized_iff _).mpr
  apply (HonestImplementationBits.len I value).output
  intro n
  simp only [digits,w,e,List.length_ofFn]

/-- A single machine, independent of the classical input values. The
result is the full finite packet. Count actual generator steps together
with the board cost, and preserve every output including failure. -/
def Implements (A : Inverter) (d : ℕ → ℕ) (p : InverterLaw d)
    (r : ℕ → ℕ) (u : ℕ → Message) : Prop :=
  ∃ (D : Decoder) (M : Machine) (time : ℕ → ℕ), Correct A D ∧ Poly id time ∧
    (∀ n, ∃ o, M.run (r n) (u n) = some o ∧
      o.output = (board A D n (d n)).encode ∧
      (board A D n (d n)).encode.length ≤ o.steps ∧
      o.steps + (board A D n (d n)).cost ≤ time n) ∧
    ∀ n y, (board A D n (d n)).run y = p n y

theorem fixed (A : Inverter) (hd : Poly id d) :
    Implements A d (A.run d) (fun n => publicSize n (d n)) (fun n => publicWord n (d n)) := by
  obtain ⟨T⟩ := build A
  exact ⟨T.decoder,T.generator,_,T.valid,T.polynomial hd,
    fun n => T.generated n (d n),T.run d⟩

theorem unary (A : Inverter) (hd : Sized d) : Implements A d (A.run d) id ones := by
  obtain ⟨D,H⟩ := correct A
  have I : Fits (id : ℕ → ℕ) (digits id) := WordAlgorithmJoin.fit.mpr (self _)
  have code := encode_computed A D I (identity _ _) ((sized_iff d).mp hd)
  obtain ⟨M,E⟩ := WordAlgorithmRelease.machine code (fits_of_computes code I)
  refine ⟨D,M,fun n => M.fuel n + charge A D n (d n),H,
    ((self id).fuel M).add (cost_poly A D hd.poly),?_,H.law d⟩
  intro n
  obtain ⟨o,run,out⟩ := E n
  obtain ⟨len,spent⟩ := M.run_bounds run
  exact ⟨o,run,out,out ▸ len,Nat.add_le_add spent (charge_bound A D n (d n))⟩

theorem evaluated (A : Inverter) {f : FunctionFamily d} (h : Evaluated f) :
    Implements A d (A.run d) id ones :=
  unary A (sized_of_evaluated h)

theorem adaptive (B : CircuitAdaptiveInverter.Inverter) (hd : Poly id d) :
    Implements B.fixed d (B.run d) (fun n => publicSize n (d n))
      (fun n => publicWord n (d n)) := by
  rw [← B.fixed_run d]
  exact fixed B.fixed hd

theorem adaptive_evaluated (B : CircuitAdaptiveInverter.Inverter)
    {f : FunctionFamily d} (h : Evaluated f) :
    Implements B.fixed d (B.run d) id ones := by
  rw [← B.fixed_run d]
  exact evaluated B.fixed h

/-- Specialize before averaging, so fixed random tapes are included. -/
theorem adaptive_execute (B : CircuitAdaptiveInverter.Inverter) (T : Design B.fixed)
    (y : Bits m) (z : Bits (B.coins n)) :
    (board B.fixed T.decoder n m).execute y z = B.execute (payload n y z) :=
  (T.execute y z).trans (B.fixed_execute _)

end
end OwfCommit.CircuitInverterBudget
