import OwfCommit.Circuits.Participants.SelectorPorts

/-!
# Direct NAND implementation of the quantum-array selectors

From the unary security clock one finite generator writes the common
array width and sweep count and four whole NAND layouts. They cover the
boot header and gate controls, and the call header and gate controls.
Every query and every binary private dimension uses the same layouts at
that clock, with a bounded input prefix. All theorems quantify over
malformed packets, timeouts and inputs of unrestricted length.
-/

namespace OwfCommit.CircuitSelector

open CircuitModel (Controller Network Interface Port Preparation interface_ext)
open CircuitBoolean (Direct)
open FiniteGateSet (Local)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits size plus number)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmPair (pack)
open WordAlgorithmSlice (joinWords join)
open StackProgramCompose (Outputs)
open StackProgramUnary (ones)
open UniformWordMachine (Machine)
open SharedOpeningProgram (Hardware)
open Source (Query)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 2200

structure Tables where
  boot : Controls
  call : Controls
  generator : Machine

namespace Tables

variable (T : Tables) (S : Source)

def layout (S : Source) (boot call : Controls) (n : ℕ) :=
  pack (S.limit n) (joinWords (boot.layout n (S.limit n)) (call.layout (S.length n) (S.limit n)))

def budget (n : ℕ) :=
  T.generator.fuel n + T.boot.charge n (S.limit n) + T.call.charge (S.length n) (S.limit n)

structure Implements : Prop where
  generated : ∀ n, Outputs T.generator n (ones n) (layout S T.boot T.call n)
  start : ∀ n, T.boot.Describes (ones n) (S.start n)
  load : ∀ x, T.call.Describes (S.key x) (S.load x)
  polynomial : Poly id (T.budget S)

theorem direct : Direct T.boot.status.run ∧ Direct T.boot.switches.run ∧
    Direct T.call.status.run ∧ Direct T.call.switches.run :=
  ⟨T.boot.direct.1,T.boot.direct.2,T.call.direct⟩

variable {S T}

theorem synthesize (h : S.Uniform) : ∃ T : Tables, T.Implements S := by
  have F : Fits (id : ℕ → ℕ) (digits id) := WordAlgorithmJoin.fit.mpr (self _)
  have init : Fields (fun n => (ones n).length) ones S.start := by
    rw [show (fun n => (ones n).length) = id from funext fun _ => List.length_replicate]
    exact h.start
  obtain ⟨a,A⟩ := Controls.generate init
  obtain ⟨b,B⟩ := Controls.generate h.load
  have N := identity id (digits id)
  have Q := h.start.limit
  have length : Computes id (digits id) (digits S.length) :=
    plus F (plus F N (WordAlgorithmMul.times F (number F 3) Q)) (number F 9)
  have desc : Computes id (digits id) (layout S a b) :=
    WordAlgorithmPair.mk F Q (join F (a.layout_computes F N Q)
      (b.layout_computes F length Q))
  obtain ⟨M,G⟩ := WordAlgorithmRelease.machine desc (fits_of_computes desc F)
  exact ⟨⟨a,b,M⟩,G,A,B,(((self id).fuel M).add (a.polynomial (self id) h.bounded)).add
    (b.polynomial h.key_bound h.bounded)⟩

namespace Implements

variable (H : T.Implements S)

/-- The run-time definitions below evaluate the generated NAND circuits
and multiply the selected quantum matrices. The source's packet function
appears only in proofs erased at run time. -/
def startup (n : ℕ) : Preparation :=
  T.boot.start (ones n) (S.limit n) (H.start n).valid

def invoke (n d : ℕ) (w : Message) : Option (Port d) :=
  let x := Query.mk n d w
  Controls.usePort d (T.call.prepared (S.key x) (S.limit n) (H.load x).valid)
    ((H.load x).port_dim (dimension (S.limit n) d (S.packet n w)))

theorem initialize_eq (n : ℕ) :
    H.startup n = CircuitModel.boot (S.limit n)
      (S.packet n (SharedOpeningProgram.Query.source n).encode) :=
  (H.start n).start_eq.trans (initial_eq _ _)

theorem invoke_eq (n d : ℕ) (w : Message) :
    H.invoke n d w = CircuitModel.call (S.limit n) d (S.packet n w) :=
  ((H.load ⟨n,d,w⟩).use_eq (dimension (S.limit n) d (S.packet n w))).trans
    (CircuitSelector.invoke_eq _ _ _)

include H in
theorem received (x : Query) :
    T.call.received (S.key x) = (S.packet x.clock x.message).isSome :=
  (H.load x).status.1

theorem accepted (x : Query) :
    T.call.accepted (S.key x) = (H.invoke x.clock x.dim x.message).isSome := by
  rw [H.invoke_eq]
  exact (H.load x).status.2.1.trans (invoke_enabled _ _ _)

theorem rejected (x : Query) (bad : H.invoke x.clock x.dim x.message = none) :
    (T.call.array (S.key x) (S.limit x.clock)).matrix = 1 ∧
      ∀ (k : Fin (S.limit x.clock)) (g : Local (S.limit x.clock)) (b : Bool),
        T.call.switches.run (address (S.key x) k g b) = [false] := by
  apply (H.load x).failure
  rw [← (H.load x).good,H.accepted,bad]
  exact Bool.false_ne_true

def replace (I : Interface) : Interface where
  cap := I.cap
  source := H.startup
  load := H.invoke
  read := I.read
  bound := I.bound

end Implements

end Tables

/-- The complete measured interface is unchanged even for a general
NAND clock whose output may be longer than its public array. -/
theorem network (B : Network) :
    ∃ (T : Tables) (H : T.Implements (Source.network B)),
      H.replace B.denote = B.denote := by
  obtain ⟨T,H⟩ := Tables.synthesize (Source.network_uniform B)
  exact ⟨T,H,interface_ext rfl (funext H.initialize_eq)
    (funext fun n => funext fun d => funext (H.invoke_eq n d)) rfl⟩

/-- The controller's own clock fixes the quantum array. Its compilation
to a finite word machine may use a longer clock. -/
theorem controller (A : Controller) :
    ∃ (T : Tables) (H : T.Implements (Source.controller A)),
      H.replace A.denote = A.denote := by
  obtain ⟨T,H⟩ := Tables.synthesize (Source.controller_uniform A)
  exact ⟨T,H,interface_ext rfl (funext H.initialize_eq)
    (funext fun n => funext fun d => funext (H.invoke_eq n d)) rfl⟩

theorem ofHardware (M : Hardware) :
    ∃ (T : Tables) (H : T.Implements (Source.network (Network.ofHardware M))),
      H.replace (Network.ofHardware M).denote = CircuitModel.machine M := by
  obtain ⟨T,H,e⟩ := network (Network.ofHardware M)
  exact ⟨T,H,e.trans (Network.hardware_eq M)⟩

theorem ofController (A : Controller) :
    ∃ (T : Tables) (H : T.Implements (Source.network (Network.ofController A))),
      H.replace (Network.ofController A).denote = A.denote := by
  obtain ⟨T,H,e⟩ := network (Network.ofController A)
  exact ⟨T,H,e.trans (Network.controller_eq A)⟩

/-- Even when the raw message and dimension are very long, exactly these
two prefixes determine every bit supplied to the call controller. -/
theorem Source.key_agree (S : Source) (n d e : ℕ) (u v : Message)
    (dims : low (S.limit n) d = low (S.limit n) e)
    (same : u.take (S.limit n) = v.take (S.limit n)) :
    S.key ⟨n,d,u⟩ = S.key ⟨n,e,v⟩ := by
  simp only [Source.key,CircuitBoolean.Clock.pad_agree dims,
    CircuitBoolean.Clock.pad_agree same]

theorem Controls.Describes.active_array {D : Controls} {u : Message} {j : Job}
    (h : D.Describes u j) (ok : j.Good) :
    D.array u j.limit = CircuitModel.array j.limit j.limit (j.width ok) j.block.forward :=
  h.array_eq.trans (j.circuit_eq ok)

/-- Characterization for a single gate and orientation. Timeouts, invalid
streams and padding are all covered by the same lookup equation. -/
theorem Controls.Describes.switch_iff {D : Controls} {u : Message} {j : Job}
    (h : D.Describes u j) (k : Fin j.limit) (g : Local j.limit) (b : Bool) :
    D.switches.run (address u k g b) = [true] ↔
      j.steps[k.val]? = some (FiniteGateSet.stepOf g b) := by
  rw [h.enable]
  simp only [List.cons.injEq,and_true]
  exact CircuitGates.place_active j.limit j.steps k g b

namespace Tables.Implements

variable {T : Tables} {S : Source} (H : T.Implements S)
include H

theorem boot_accept (n : ℕ) : T.boot.accepted (ones n) = true ↔
    ∃ v p tail b, S.packet n (SharedOpeningProgram.Query.source n).encode = some v ∧
      GraphWire.readUnary v = some (p,tail) ∧ GateStream.decode tail = some b ∧
      p ≤ b.qubits ∧ b.size ≤ S.limit n :=
  (H.start n).good.trans initial_ready

theorem boot_switch (n : ℕ) (k : Fin (S.limit n)) (g : Local (S.limit n)) (b : Bool) :
    T.boot.switches.run (address (ones n) k g b) = [true] ↔
      (S.start n).steps[k.val]? = some (FiniteGateSet.stepOf g b) :=
  (H.start n).switch_iff k g b

theorem call_switch (x : Query) (k : Fin (S.limit x.clock)) (g : Local (S.limit x.clock))
    (b : Bool) : T.call.switches.run (address (S.key x) k g b) = [true] ↔
      (S.load x).steps[k.val]? = some (FiniteGateSet.stepOf g b) :=
  (H.load x).switch_iff k g b

end Tables.Implements

end
end OwfCommit.CircuitSelector
