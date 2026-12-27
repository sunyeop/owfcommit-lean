import OwfCommit.Circuits.GateLists.BooleanClock
import OwfCommit.Simulation.VerifierInput.Field

/-!
# Uniform evaluation of public-parameter NAND controllers

The generator, run on unary `n`, supplies both the input limit and the
complete list of circuits. The input width can be unrelated to `n`.
All the routines below take a computation of the public parameter, so
they can also be applied to fields computed from a larger message.
-/
namespace OwfCommit.CircuitBoolean.Clock

open StackProgramCode (Word)
open StackProgramUnary (ones)
open StackProgramCompose (Outputs)
open UniformWordMachine (Machine Result)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits number plus size)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmPair (pack pair)
open WordAlgorithmLoop (Range)
open WordAlgorithmFrame (leading leading_pack)
open WordAlgorithmFields (fields)
open GateArithmeticTable (room index)
open GateArithmeticPacket (cat)
open WordAlgorithmPredicate (iteWord natLt)
open WordAlgorithmTotal (report output)
open VerifierInputField (after after_pack)

open private OwfCommit.CircuitBoolean.uniform_net OwfCommit.CircuitBoolean.select
  OwfCommit.CircuitBoolean.unpack from OwfCommit.Circuits.GateLists.BooleanLayout

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable (C : Clock)

private theorem input : Fits (id : ℕ → ℕ) (digits id) :=
  WordAlgorithmJoin.fit.mpr (self _)

theorem generator_computes :
    Computes id (digits id) (pair C.limit (fun n => (C.layout n).encode)) :=
  WordAlgorithmInvoke.computes C.generator input (self _) C.emits

theorem limit_uniform : Computes id (digits id) (digits C.limit) :=
  (OwfCommit.CircuitBoolean.unpack input C.generator_computes).1

theorem layout_uniform : Computes id (digits id) (fun n => (C.layout n).encode) :=
  (OwfCommit.CircuitBoolean.unpack input C.generator_computes).2

theorem capacity_uniform :
    Computes id (digits id) (digits fun n => (C.layout n).capacity) :=
  (OwfCommit.CircuitBoolean.unpack input (n := fun n => (C.layout n).capacity)
    (w := fun n => fields fun i => ((C.layout n).net i).encode) C.layout_uniform).1

theorem limit_poly : Poly id C.limit := size input C.limit_uniform

theorem capacity_poly : Poly id (fun n => (C.layout n).capacity) :=
  size input C.capacity_uniform

theorem limit_machine : ∃ M : Machine, ∀ n, Outputs M n (ones n) (ones (C.limit n)) :=
  WordAlgorithmRelease.machine C.limit_uniform (fits_of_computes C.limit_uniform input)

variable {Y : Type} {r n : Y → ℕ} {u w : Y → Word}

theorem limit_computes (F : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun y => C.limit (n y)) :=
  N.seq ((C.limit_uniform.restrict n).raise (size F N))

theorem layout_computes (F : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (fun y => (C.layout (n y)).encode) :=
  N.seq ((C.layout_uniform.restrict n).raise (size F N))

theorem capacity_computes (F : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun y => (C.layout (n y)).capacity) :=
  N.seq ((C.capacity_uniform.restrict n).raise (size F N))

/-- Extract one full output circuit, including its width and gate table. -/
theorem net_computes (F : Fits r u) (N : Computes r u (digits n))
    (i : ∀ y, Fin ((C.layout (n y)).capacity+1))
    (I : Computes r u (digits fun y => (i y).val)) :
    Computes r u (fun y => ((C.layout (n y)).net (i y)).encode) := by
  have body := (OwfCommit.CircuitBoolean.unpack F
    (n := fun y => (C.layout (n y)).capacity)
    (w := fun y => fields fun j => ((C.layout (n y)).net j).encode)
    (C.layout_computes F N)).2
  exact OwfCommit.CircuitBoolean.select
    (z := fun y j => ((C.layout (n y)).net j).encode) F body i I

theorem net_size_computes (F : Fits r u) (N : Computes r u (digits n))
    (i : ∀ y, Fin ((C.layout (n y)).capacity+1))
    (I : Computes r u (digits fun y => (i y).val)) :
    Computes r u (digits fun y => ((C.layout (n y)).net (i y)).1+1) := by
  have last := WordAlgorithmScan.prefixLen F (C.net_computes F N i I)
  apply WordAlgorithmSum.numEq (plus F last (number F 1))
  intro y
  rw [Net.encode,leading_pack]

theorem wireCount_computes (F : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun y => (C.layout (n y)).wireCount) := by
  have count := plus F (C.capacity_computes F N) (number F 1)
  apply WordAlgorithmSum.sum F count (f := fun y i => ((C.layout (n y)).net i).1+1)
  exact C.net_size_computes (room F count) (GateArithmeticTable.lift F count N)
    (fun j => j.2) (index F count)

theorem layerWork_computes (F : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun y => C.layerWork (n y)) := by
  have count := plus F (C.capacity_computes F N) (number F 1)
  apply WordAlgorithmSum.sum F count (f := fun y i => (((C.layout (n y)).net i).1+1)^2)
  have length := C.net_size_computes (room F count) (GateArithmeticTable.lift F count N)
    (fun j => j.2) (index F count)
  exact WordAlgorithmMul.power (room F count) length 2

theorem cost_computes (F : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun y => C.cost (n y)) := by
  have gen := WordAlgorithmMul.fuel F N C.generator.coefficient C.generator.degree
  have reads := WordAlgorithmMul.times F (number F 2)
    (plus F (C.limit_computes F N) (number F 1))
  have scans := WordAlgorithmMul.times F (number F 2)
    (plus F (C.capacity_computes F N) (number F 1))
  exact plus F (plus F (plus F gen reads) (C.wireCount_computes F N)) scans

/-- The numerical circuit budget can itself be generated in unary. -/
theorem budget_machine : ∃ M : Machine, ∀ n,
    Outputs M n (ones n) (ones (C.cost n + C.layerWork n)) := by
  have code := plus input (C.cost_computes input (identity _ _))
    (C.layerWork_computes input (identity _ _))
  exact WordAlgorithmRelease.machine code (fits_of_computes code input)

/- Each address encodes the public parameter and one output position.
The fallback only makes the lookup total on out-of-range addresses. -/
private def slot (k j : ℕ) : Fin ((C.layout k).capacity+1) :=
  if h : j < (C.layout k).capacity+1 then ⟨j,h⟩ else 0

private def lookup (x : Message) : Net :=
  (C.layout (leading x)).net (C.slot (leading x) (x.length - (leading x+1)))

private theorem lookup_key (k : ℕ) (i : Fin ((C.layout k).capacity+1)) :
    C.lookup (key k i.val) = (C.layout k).net i := by
  have hl : leading (key k i.val) = k := leading_pack ..
  rw [lookup,hl,key_length,show k+(i.val+1)-(k+1) = i.val by omega,slot,dite_eq_left i.isLt]

private theorem access :
    CircuitNP.Uniform (fun x => (C.lookup x).1) (fun x => (C.lookup x).2) := by
  have F : Fits List.length (id : Message → Message) := self _
  have head := WordAlgorithmScan.prefixLen F (identity _ _)
  have word := C.layout_computes F head
  obtain ⟨cap,body⟩ := OwfCommit.CircuitBoolean.unpack F
    (n := fun x => (C.layout (leading x)).capacity)
    (w := fun x => fields (fun i => ((C.layout (leading x)).net i).encode)) word
  have position := WordAlgorithmSub.minus F (WordAlgorithmLength.length F)
    (plus F head (number F 1))
  have test := natLt F position (plus F cap (number F 1))
  let j := fun x : Message => C.slot (leading x) (x.length - (leading x+1))
  have J : Computes List.length id (digits fun x => (j x).val) := by
    apply (iteWord F test position (number F 0)).output
    intro x
    simp only [j,slot,id_eq,digits]
    split <;> simp_all
  apply OwfCommit.CircuitBoolean.uniform_net (A := C.lookup)
  exact OwfCommit.CircuitBoolean.select
    (z := fun x i => ((C.layout (leading x)).net i).encode) F body j J

/-- Evaluate the NAND gates with the supplied input bits. The gate
descriptions depend only on the public parameter and the output index. -/
theorem eval_computes (F : Fits r u) (N : Computes r u (digits n)) (W : Computes r u w) :
    Computes r u (fun y => (C.layout (n y)).run (w y)) := by
  have U := C.access
  have count := plus F (C.capacity_computes F N) (number F 1)
  apply WordAlgorithmTable.bits F count (g := fun y i => ((C.layout (n y)).net i).eval (w y))
  let p := fun j : Range (fun y => (C.layout (n y)).capacity+1) => j.1
  let x := fun j => key (n (p j)) j.2.val
  have fit := room F count
  have word := (WordAlgorithmPair.tail fit).seq (W.restrict p)
  have K : Computes _ _ x := WordAlgorithmPair.mk fit
    (GateArithmeticTable.lift F count N) (index F count)
  have last := K.seq ((U.size.restrict x).raise (fits_of_computes K fit))
  have values := CircuitNP.uniform_assign U fit K word
  have bit := WordAlgorithmBit.readBit
    (v := fun j => CircuitNP.assign (C.lookup (x j)).2 (w (p j)))
    (i := fun j => Fin.last (C.lookup (x j)).1) fit values last
  apply bit.output
  intro j
  change [(C.lookup (key (n j.1) j.2.val)).eval (w j.1)] =
    [((C.layout (n j.1)).net j.2).eval (w j.1)]
  rw [lookup_key]

theorem pad_computes (F : Fits r u) (N : Computes r u (digits n)) (W : Computes r u w) :
    Computes r u (fun y => pad (C.limit (n y)) (w y)) := by
  have L := C.limit_computes F N
  have part := WordAlgorithmSlice.take F W L
  have zeros := WordAlgorithmBit.uniformBits F
    (WordAlgorithmSub.minus F L (HonestImplementationBits.len F part)) false
  have code := cat F part (zeros.seq (WordAlgorithmRelease.putConst r _ [true]))
  exact code.output (fun _ => (pad_eq ..).symm)

/-- An arbitrary generator may produce a malformed report. A string
without the step delimiter decodes to timeout, even if nonempty. -/
theorem report_read (v : Word) :
    report (read v) = if leading v < v.length then v else [] := by
  rcases WordAlgorithmFrame.decompose v with e | ⟨t,e⟩
  · have len : v.length = leading v := by simpa [ones] using congrArg List.length e
    rw [ite_eq_right (by omega),e,read,WordAlgorithmFrame.read_all]
    rfl
  · generalize leading v = k at e
    rw [e,ite_eq_left (by rw [WordAlgorithmPair.pack_len]; omega)]
    rw [read,show GraphWire.readUnary (pack k t) = some (k,t) from GraphWire.readUnary_prefix ..]
    rfl

/-- The external delimiter for the output word costs one bit. This
bound also covers malformed component outputs and an empty capacity. -/
theorem report_le_capacity (k : ℕ) (v : Message) :
    (report (C.run k v)).length ≤ (C.layout k).capacity := by
  rw [run,report_read]
  split
  · have le (z : Message) : (z.dropWhile (fun b => !b)).length ≤ z.length := by
      induction z with
      | nil => exact le_rfl
      | cons b z ih =>
        cases b
        · exact ih.trans (Nat.le_succ _)
        · exact le_rfl
    unfold CircuitNP.decode
    rw [List.length_reverse,List.length_drop]
    apply Nat.sub_le_iff_le_add.mpr
    apply (le _).trans
    rw [List.length_reverse,Layout.run,List.length_ofFn]
  · exact Nat.zero_le _

theorem result_le_capacity {k : ℕ} {v : Message} {a : Result}
    (h : C.run k v = some a) :
    a.steps + (a.output.length+1) ≤ (C.layout k).capacity := by
  have bound := C.report_le_capacity k v
  rwa [h,report,WordAlgorithmPair.pack_len] at bound

theorem value_le_capacity (k : ℕ) (v : Message) :
    (C.value k v).length ≤ (C.layout k).capacity := by
  unfold value
  cases h : C.run k v with
  | none => exact Nat.zero_le _
  | some a =>
    change a.output.length ≤ _
    have le := C.result_le_capacity h
    omega

/-- Total evaluation with exact timeout, step count, and output. -/
theorem report_computes (F : Fits r u) (N : Computes r u (digits n)) (W : Computes r u w) :
    Computes r u (fun y => report (C.run (n y) (w y))) := by
  have raw := MachineNP.Prepare.decode F (C.eval_computes F N (C.pad_computes F N W))
  have ok := natLt F (WordAlgorithmScan.prefixLen F raw) (HonestImplementationBits.len F raw)
  exact (iteWord F ok raw (WordAlgorithmRelease.erase F)).output fun _ => (report_read _).symm

theorem value_computes (F : Fits r u) (N : Computes r u (digits n)) (W : Computes r u w) :
    Computes r u (fun y => C.value (n y) (w y)) := by
  have code := C.report_computes F N W
  have body := WordAlgorithmSlice.drop F code
    (plus F (WordAlgorithmScan.prefixLen F code) (number F 1))
  apply body.output
  intro y
  change after (report (C.run (n y) (w y))) = output (C.run (n y) (w y))
  cases C.run (n y) (w y) with
  | none => rfl
  | some a => exact after_pack _ _

theorem steps_computes (F : Fits r u) (N : Computes r u (digits n)) (W : Computes r u w) :
    Computes r u (digits fun y => ((C.run (n y) (w y)).map Result.steps).getD 0) := by
  apply (WordAlgorithmScan.prefixLen F (C.report_computes F N W)).output
  intro y
  simp only [digits]
  cases C.run (n y) (w y) with
  | none => rfl
  | some a => simp [report]

theorem success_computes (F : Fits r u) (N : Computes r u (digits n)) (W : Computes r u w) :
    Computes r u (fun y => [(C.run (n y) (w y)).isSome]) := by
  have len := HonestImplementationBits.len F (C.report_computes F N W)
  apply (natLt F (number F 0) len).output
  intro y
  cases h : C.run (n y) (w y) <;> simp [h,report]

/-- One fixed transducer works for all parameters and all padded queries.
Its polynomial time bound is in `n` alone. -/
theorem padded_machine : ∃ M : Machine, ∀ n w,
    Outputs M n (pack n (pad (C.limit n) w)) (report (C.run n w)) := by
  let p := fun y : ℕ × Message => y.1
  let v := fun y : ℕ × Message => pad (C.limit (p y)) y.2
  have bounded : Fits p v := by
    simp only [Fits,v,pad_length]
    exact (C.limit_poly.restrict p).add (const p 1)
  have F := WordAlgorithmPair.bounded (self p) bounded
  have W := MachineNP.Prepare.decode F (WordAlgorithmPair.tail F)
  have code := C.report_computes F (WordAlgorithmPair.head F) W
  obtain ⟨M,works⟩ := WordAlgorithmRelease.machine code (fits_of_computes code F)
  refine ⟨M,fun n w => ?_⟩
  have e : C.run n w = C.run n (CircuitNP.decode (pad (C.limit n) w)) :=
    C.run_agree n (by simp)
  rw [e]
  exact works (n,w)

end OwfCommit.CircuitBoolean.Clock
