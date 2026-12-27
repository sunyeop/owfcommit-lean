import OwfCommit.Circuits.Inverters.Inverter
import OwfCommit.Machines.InstructionReading.Reverse
import OwfCommit.Machines.WordAlgorithms.Total
import OwfCommit.Machines.WordAlgorithms.Predicate

/-! # From any clocked inverter call to length-only wiring

The generator sees classical input wires, including fresh coins. The
enable logic itself has a single uniform description. Inactive locations
implement all failure cases, including a readout that would have fit only
after padding. In rewind mode the reflected and inverse passes are materialized.
-/
namespace OwfCommit.CircuitInverter

open UniformWordMachine (Machine)
open UniformInverter (PhysicalStep Readout Mode blockWord blockWord_length_le)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmPair (pack)
open WordAlgorithmJoin (digits plus number)
open WordAlgorithmPredicate (Checks natLt transfer iteWord)
open VerifierInputBlock (candidate fields recover valid)
open GateStream (Block decode rawStep encodeStep)
open VerifierInputList (Commands)
open CircuitBorn (widen widen_raw)
open CircuitGates (place)
open StackProgramUnary (ones)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

variable (M : Machine) (R : Readout) (m : Mode)

def data (x : Input) := WordAlgorithmTotal.output (M.run x.1 (query x))

theorem output_length (x : Input) : (data M x).length ≤ M.fuel x.1 := by
  unfold data WordAlgorithmTotal.output
  cases h : M.run x.1 (query x) with
  | none => exact Nat.zero_le _
  | some a =>
    have b := M.run_bounds h
    exact b.1.trans b.2

abbrev Ready (x : Input) :=
  (decode (data M x)).isSome = true ∧ R.Fits x.1 (candidate (data M x)).qubits

theorem decoded {v : Message} {b : Block} (h : decode v = some b) : candidate v = b := by
  rw [CanonicalGateStream.encode_of_decode h,recover]

theorem room (x : Input) (ok : Ready M R x) :
    (candidate (data M x)).qubits ≤ M.fuel x.1 ∧
    (blockWord m (candidate (data M x))).length ≤ 3 * M.fuel x.1 := by
  obtain ⟨b,h⟩ := Option.isSome_iff_exists.mp ok.1
  rw [decoded h]
  have bound := (GateStream.decode_size h).trans (output_length M x)
  have size := blockWord_length_le m b
  unfold Block.size at *
  omega

def list (x : Input) : List (PhysicalStep (M.fuel x.1)) :=
  if h : Ready M R x then
    widen (blockWord m (candidate (data M x))) (room M R m x h).1
  else []

theorem list_length (x : Input) : (list M R m x).length ≤ 3 * M.fuel x.1 := by
  unfold list
  split
  · rw [CircuitBorn.widen_length]
    exact (room M R m x ‹_›).2
  · exact Nat.zero_le _

abbrev extent (x : Input) := (query x).length

theorem size_computed : Computes extent query (digits Prod.fst) :=
  WordAlgorithmPair.head (a := Prod.fst) (v := Prod.snd) (self extent)

theorem data_computed : Computes extent query (data M) :=
  (WordAlgorithmTotal.machine (self extent) M (identity extent query) size_computed).2.1

theorem fits_computed {X : Type} {r n q : X → ℕ} {u : X → Message}
    (input : Fits r u) (N : Computes r u (digits n)) (Q : Computes r u (digits q)) :
    Checks r u (fun x => R.Fits (n x) (q x)) := by
  have F := number input R.flag
  have B := number input R.first
  have E := plus input B N
  have l := natLt input F Q
  have len := WordAlgorithmPredicate.not input (natLt input Q E)
  have sep := WordAlgorithmPredicate.not input (WordAlgorithmPredicate.and input
    (WordAlgorithmPredicate.not input (natLt input F B)) (natLt input F E))
  apply transfer (WordAlgorithmPredicate.and input l (WordAlgorithmPredicate.and input len sep))
  intro x
  unfold Readout.Fits
  omega

theorem ready_computed : Checks extent query (Ready M R) := by
  have H : Fits extent query := self extent
  have ok : Checks extent query (fun x => (decode (data M x)).isSome = true) := by
    simpa only [Checks,Bool.decide_eq_true] using
      valid H (data_computed M)
  exact WordAlgorithmPredicate.and H ok
    (fits_computed R H size_computed (fields H (data_computed M)).qubits)

theorem commands : Commands extent query (fun x => (list M R m x).map rawStep) := by
  have H : Fits extent query := self extent
  have decodedList := InstructionReaderReverse.commands m H (fields H (data_computed M))
  have silent := WordAlgorithmRelease.literal H (WordAlgorithmSequence.serial encodeStep [])
  apply (iteWord H (ready_computed M R) decodedList silent).output
  intro x
  change _ = WordAlgorithmSequence.serial encodeStep ((list M R m x).map rawStep)
  by_cases good : Ready M R x
  · rw [ite_eq_left good,list,dite_eq_left good,widen_raw]
  · rw [ite_eq_right good,list,dite_eq_right good,List.map_nil]

theorem size_fuel : Sized M.fuel :=
  (sized_iff _).mpr (WordAlgorithmMul.fuel (WordAlgorithmJoin.fit.mpr (self id))
    (identity id (digits id)) M.coefficient M.degree)

theorem size_depth : Sized (fun n => 3 * M.fuel n) := by
  have H : Fits id (digits id) := WordAlgorithmJoin.fit.mpr (self id)
  exact (sized_iff _).mpr (WordAlgorithmMul.times H (number H 3) ((sized_iff _).mp (size_fuel M)))

theorem size_zero : Sized (fun _ => 0) :=
  (sized_iff _).mpr (number (WordAlgorithmJoin.fit.mpr (self id)) 0)

def lower : Inverter where
  coins _ := 0
  qubits := M.fuel
  sweeps n := 3 * M.fuel n
  layout := R
  circuit x := place (3 * M.fuel x.1) (list M R m x)
  fixed _ := rfl
  coins_uniform := size_zero
  qubits_uniform := size_fuel M
  sweeps_uniform := size_depth M
  controller := by
    obtain ⟨f,h,k⟩ := CircuitSimulatorMask.access (u := query)
      (w := list M R m) (t := fun x => 3 * M.fuel x.1) (commands M R m)
    exact ⟨f,h.direct,k⟩

theorem lower_execute (x : Input) : (lower M R m).execute x =
    match decode (data M x) with
    | none => PMF.pure none
    | some b => UniformInverter.runBlock m R x.1 b := by
  change (CircuitBorn.born (place (3 * M.fuel x.1) (list M R m x))).map
    (R.read x.1 (M.fuel x.1)) = _
  by_cases ok : Ready M R x
  · have read : decode (data M x) = some (candidate (data M x)) := by
      obtain ⟨b,e⟩ := Option.isSome_iff_exists.mp ok.1
      rw [decoded e,e]
    rw [list,dite_eq_left ok,read]
    exact (CircuitBorn.read_widen _ (room M R m x ok).1 _ (room M R m x ok).2 R x.1 ok.2).trans
      (by simp [UniformInverter.runBlock,ok.2])
  · rw [list,dite_eq_right ok,CircuitBorn.read_empty]
    cases h : decode (data M x) with
    | none => rfl
    | some b =>
      have bad : ¬ R.Fits x.1 b.qubits := by
        intro fit
        exact ok ⟨by simp [h],by rwa [decoded h]⟩
      simp [UniformInverter.runBlock,bad]

theorem lower_call {d : ℕ → ℕ} (Q : UniformInverter.QuantumCode d) :
    (lower Q.machine Q.layout Q.mode).run d = Q.execute := by
  funext n y
  have z (x : Bits 0) : List.ofFn y ++ List.ofFn x = List.ofFn y := by simp
  let F : Message → PMF (Option (Bits n)) := fun w =>
    (lower Q.machine Q.layout Q.mode).execute (n,w)
  change ((PMF.uniformOfFintype (Bits 0)).bind fun x => F (List.ofFn y ++ List.ofFn x)) = _
  simp only [z,PMF.bind_const]
  unfold F
  rw [lower_execute]
  have inword : query (n,List.ofFn y) = UniformInverter.inputWord n y := by
    simp [query,pack,ones,UniformInverter.inputWord,GateStream.unary,List.append_assoc]
  have parsed : decode (data Q.machine (n,List.ofFn y)) = Q.parsed n y := by
    simp only [data,WordAlgorithmTotal.output,inword,UniformInverter.QuantumCode.parsed,
      GateStream.decodeMetered_fst]
    cases Q.machine.run n (UniformInverter.inputWord n y) <;> rfl
  rw [parsed]
  rfl

end
end OwfCommit.CircuitInverter
