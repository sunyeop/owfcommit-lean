import OwfCommit.Circuits.Printing.Public

/-!
# One total TM0 prints a complete list of physical rounds

Each word is framed, so the machines can vary the number of working
qubits from one round to another. The private register is never reset.
-/
namespace OwfCommit.PrintedCircuit

open ClassicalInteraction SequentialSoundness
open CircuitSimulator (Algorithm publicInput)
open CircuitSimulatorTrace (wires)
open CircuitFrames (unpack unpack_pack entries entries_fields)
open WordAlgorithmPair (pack mk)
open WordAlgorithmFields (fields_eq)
open WordAlgorithmCalc (Computes Fits)
open WordAlgorithmGrowth (Poly)
open WordAlgorithmFlush (fits_of_computes)
open GateArithmeticTable (room)
open WordAlgorithmTable (Given table)
open WordAlgorithmScan (wrap)
open UniformTuringMachine (Polynomial computes_iff)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000
set_option maxRecDepth 3000

structure Writer where
  output : Message → Message
  time : Polynomial List.length id output

theorem Writer.bound (W : Writer) : Poly List.length (fun v => (W.output v).length) :=
  fits_of_computes ((computes_iff _).mp W.time) (WordAlgorithmGrowth.self _)

def listCode {n : ℕ} (f : Fin n → Message) := pack n (WordAlgorithmFields.fields f)

def readList (s : Message) : List Message :=
  let t := unpack s
  entries t.1 t.2

theorem read_list {n : ℕ} (f : Fin n → Message) :
    readList (listCode f) = List.ofFn f := by
  simp only [readList,listCode,unpack_pack,entries_fields]

theorem list_computes {X : Type} {u : X → Message} {r n : X → ℕ}
    {f : ∀ x, Fin (n x) → Message} (input : Fits r u)
    (N : Computes r u (WordAlgorithmJoin.digits n)) (each : Given r u n f) :
    Computes r u (fun x => listCode (f x)) := by
  have h := table (f := fun x i => GraphWire.frame (f x i)) input N
    (wrap (room input N) each)
  exact mk input N (h.output fun x => (fields_eq _).symm)

variable (B : Algorithm)

def file (x : Instance) := listCode fun i => tape B (x.stage i)

theorem stage_words : Given Instance.bytes Instance.input Instance.rounds
    (fun x i => tape B (x.stage i)) := by
  have F := room Instance.room_input Instance.count
  have src := Instance.inputs
  unfold Given at src ⊢
  exact src.seq (((prints B.driver).restrict _).raise (fits_of_computes src F))

theorem file_code : Instance.ComputesOn (file B) :=
  list_computes Instance.room_input Instance.count (stage_words B)

theorem file_fit : Poly Instance.size (fun x => (file B x).length) :=
  (fits_of_computes (file_code B) Instance.room_input).raise Instance.input_size

theorem writer : ∃ W : Writer, ∀ x, W.output (Instance.input x) = file B x := by
  obtain ⟨f,h,eq⟩ := CircuitSimulatorMask.total (file_code B)
  exact ⟨⟨f,(computes_iff f).mpr h⟩,eq⟩

def stages (p : ℕ) : List Message → Option (List (Instrument Unit (2^p)))
  | [] => some []
  | s::l => do
    let I ← execute p s
    let t ← stages p l
    return I::t

theorem collected {p : ℕ} {X : Type} (u : X → Message) (a : X → Instrument Unit (2^p))
    (e : ∀ x, execute p (u x) = some (a x)) (l : List X) :
    stages p (l.map u) = some (l.map a) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [stages,e,ih]

def play (p : ℕ) (s : Message) : Option (Instrument Unit (2^p)) :=
  (stages p (readList s)).map SequentialVerifier.sequence

theorem sequence (x : Instance) :
    play (wires x.d) (file B x) = some (B.graph x.n x.h x.graph x.d) := by
  rw [play,file,read_list,Algorithm.graph,List.ofFn_eq_map,List.ofFn_eq_map]
  rw [collected (fun i => tape B (x.stage i)) (fun i => B.runRound (x.stage i))
    (fun i => exact B (x.stage i))]
  rfl

theorem whole : ∃ W : Writer, ∀ (x : Instance) {r : ℕ} (ρ : JointOperator (2^wires x.d) r),
    (play (wires x.d) (W.output (Instance.input x))).map (fun I => I.branch () ρ) =
      some ((B.graph x.n x.h x.graph x.d).branch () ρ) := by
  obtain ⟨W,e⟩ := writer B
  refine ⟨W,fun x {_} ρ => ?_⟩
  rw [e,sequence]
  rfl

end
end OwfCommit.PrintedCircuit
