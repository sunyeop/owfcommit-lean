import OwfCommit.Circuits.Transcript.PadDefs
import OwfCommit.Circuits.Control.FeedforwardCode
import OwfCommit.Simulation.Randomness.InitCommands

/-!
# Uniform generation of a circuit with a private log

Extending the data by a fresh register preserves every old instruction
descriptor. One more descriptor writes the computed mask. The generator
emits its frame after the original body and increments the instruction
count. Branching on a computable predicate is allowed before extending
the circuit, even when the two branches have different widths.
-/
namespace OwfCommit.TranscriptCircuit

open CircuitDefer (Program Uniform describe counts Descriptor Given)
open CircuitFeedforward (instruction body encode instruction_iff body_iff encode_iff poly_iff)
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmGrowth (Poly)
open WordAlgorithmJoin (digits plus number)
open WordAlgorithmPredicate (Checks)
open WordAlgorithmRelease (literal)
open SimulatorCoinsInitWord (write)
open GateStream (rawStep)
open GraphWire (frame)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000

variable {X : Type} {r b q s : X → ℕ} {u : X → Message}
  {A : ∀ x, Program (q x) (s x)} {mask : ∀ x, Bits (b x)}

theorem body_descriptors {p k : ℕ} (P : Program p k) :
    body P = (P.map describe).flatMap (fun d => frame (instruction d)) := by
  rw [body,WordAlgorithmFields.fields_eq,List.flatMap_map]
  let f := fun a => frame (instruction (describe (q := p) (s := k) a))
  change (List.finRange P.length).flatMap (f ∘ P.get) = P.flatMap f
  rw [List.flatMap_def,← List.ofFn_eq_map,← List.map_ofFn,List.ofFn_get,List.flatMap_def]

theorem log_uniform (F : Fits r u) (G : Uniform r u A) (B : Computes r u (digits b))
    (M : Computes r u (fun x => List.ofFn (mask x))) :
    Uniform r u (fun x => log (b x) (A x) (mask x)) := by
  have Q := plus F G.data B
  have N : Computes r u (digits (counts (fun x => log (b x) (A x) (mask x)))) :=
    WordAlgorithmSum.numEq (plus F G.count (number F 1))
      (fun x => (log_length (b x) (A x) (mask x)).symm)
  refine ⟨Q,G.records,N,(body_iff F N).mp ?_⟩
  let d : X → Descriptor := fun x =>
    ⟨true,false,0,0,0,(write (q x+b x) (q x) (List.ofFn (mask x))).map rawStep⟩
  have D : Given r u d :=
    ⟨literal F [true],literal F [false],number F 0,number F 0,number F 0,
      SimulatorCoinsInitCommands.headerCommands F Q G.data M⟩
  have old := (body_iff F G.count).mpr G.slot
  have last := WordAlgorithmScan.wrap F ((instruction_iff F).mpr D)
  apply (GateArithmeticPacket.cat F old last).output
  intro x
  simp only [body_descriptors,describe_log,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]
  rfl

theorem uniform_iff (F : Fits r u) :
    Uniform r u A ↔ Computes r u (fun x => encode (A x)) :=
  (encode_iff F).symm.trans (poly_iff F)

/-- Equality of printed descriptions avoids transports on the two wire counts. -/
theorem uniform_of_encode {p k : X → ℕ} {D : ∀ x, Program (p x) (k x)}
    (F : Fits r u) (G : Uniform r u D) (e : ∀ x, encode (D x) = encode (A x)) :
    Uniform r u A :=
  (uniform_iff F).mpr (((uniform_iff F).mp G).output e)

theorem nil_uniform (F : Fits r u) (Q : Computes r u (digits q))
    (S : Computes r u (digits s)) :
    Uniform r u (fun x => ([] : Program (q x) (s x))) := by
  refine ⟨Q,S,number F 0,?_⟩
  exact (body_iff (A := fun x => ([] : Program (q x) (s x))) F (number F 0)).mp
    (literal F [])

/-- Branches only need to be computable on their respective domains. -/
theorem branch_uniform (F : Fits r u) {P : X → Prop} [DecidablePred P]
    (test : Checks r u P)
    (yes : Uniform (fun i : Subtype P => r i.val) (fun i => u i.val) (fun i => A i.val))
    (no : Uniform (fun i : {x // ¬ P x} => r i.val) (fun i => u i.val) (fun i => A i.val)) :
    Uniform r u A := by
  apply (uniform_iff F).mpr
  exact WordAlgorithmPredicate.branch F test
    ((uniform_iff (Poly.restrict F (fun i : Subtype P => i.val))).mp yes)
    ((uniform_iff (Poly.restrict F (fun i : {x // ¬ P x} => i.val))).mp no)

/-- Pull a program family back along an encoded query. The output widths
can depend on the decoded query. -/
theorem compose_uniform {Y : Type} {R Q S : Y → ℕ} {v : Y → Message}
    {D : ∀ y, Program (Q y) (S y)} (f : X → Y) (F : Fits r u) (H : Fits R v)
    (G : Uniform R v D) (V : Computes r u (fun x => v (f x)))
    (p : Poly r (fun x => R (f x))) :
    Uniform r u (fun x => D (f x)) :=
  (uniform_iff F).mpr (V.seq ((((uniform_iff H).mp G).restrict f).raise p))

/-- Only the active domain needs an instruction generator. Inactive
inputs supply the two widths and no instructions. -/
theorem guard_uniform (F : Fits r u) {P : X → Prop} [DecidablePred P]
    (test : Checks r u P)
    (D : ∀ i : Subtype P, Program (q i.val) (s i.val))
    (G : Uniform (fun i : Subtype P => r i.val) (fun i => u i.val) D)
    (Q : Computes (fun i : {x // ¬ P x} => r i.val) (fun i => u i.val) (digits fun i => q i.val))
    (S : Computes (fun i : {x // ¬ P x} => r i.val) (fun i => u i.val) (digits fun i => s i.val)) :
    Uniform r u (fun x => if h : P x then D ⟨x,h⟩ else []) := by
  apply branch_uniform F test
  · apply uniform_of_encode (Poly.restrict F (fun i : Subtype P => i.val)) G
    intro i
    simp [i.property]
  · have f := Poly.restrict F (fun i : {x // ¬ P x} => i.val)
    apply uniform_of_encode f (nil_uniform f Q S)
    intro i
    simp [i.property]

end OwfCommit.TranscriptCircuit
