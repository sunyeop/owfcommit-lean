import OwfCommit.Circuits.GateLists.GatesUniform
import OwfCommit.Strings.Issue

/-!
# Uniform circuit senders for sequential string commitments

The private register has fixed width at each security parameter.
A send operation couples it to a fresh suffix and measures that suffix.
Each of the three circuits is specified by its shape and local enable
tests. The generators may use the full transcript and classical control.
The opening and acceptance maps are classical functions of a basis label.
-/
namespace OwfCommit.CircuitStringCommitment

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits plus)
open WordAlgorithmRelease (literal)
open CircuitSimulatorMask (Access access_of_commands)
open CircuitGates (Circuit place place_word commands_of_access size_polynomial wiring)
open VerifierInputList (Commands)
open VerifierInputWalk (Steps)
open GateStream (rawStep)
open StringCommitment (Generated Request)
open TerminalCircuitArm (Coord desc)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 2000

/-- Uniform access to individual classical bits of the control table.
The width is supplied by the caller. -/
structure Indexed {X : Type} {q : X → ℕ} (r : X → ℕ) (u : X → Word)
    (C : ∀ x, Circuit (q x)) : Prop where
  depth : Computes r u (digits fun x => (C x).depth)
  enable : Access r u C

variable {X : Type} {q : X → ℕ} {r : X → ℕ} {u : X → Word}

theorem Indexed.code {C : ∀ x, Circuit (q x)} (a : Indexed r u C)
    (input : Fits r u) (width : Computes r u (digits q)) :
    Commands r u (fun x => (C x).word.map rawStep) :=
  commands_of_access input width a.depth a.enable

/-- Count the enabled positions in the wiring, allowing several per sweep. -/
def activeCount {p : ℕ} (C : Circuit p) : ℕ :=
  ∑ d : Fin C.depth, ((wiring p).filter (fun a => C.enabled d a.1 a.2)).length

theorem activeCount_eq {p : ℕ} (C : Circuit p) : activeCount C = C.word.length := by
  simp only [activeCount,Circuit.word,CircuitGates.lower,List.length_flatMap,
    List.map_ofFn,List.sum_ofFn,Function.comp_def,CircuitGates.active,List.length_map]

def sequence {p : ℕ} (w : Steps p) : Circuit p := place w.length w

@[simp] theorem sequence_word {p : ℕ} (w : Steps p) : (sequence w).word = w :=
  place_word _ _ le_rfl

theorem indexed_sequence (input : Fits r u) {w : ∀ x, Steps (q x)}
    (W : Commands r u (fun x => (w x).map rawStep)) :
    Indexed r u (fun x => sequence (w x)) := by
  refine ⟨?_,access_of_commands (fun x => (w x).length) W⟩
  exact WordAlgorithmSum.numEq (WordAlgorithmSequence.count input W)
    (fun _ => List.length_map _)

structure Sender (m : ℕ → ℕ) where
  width : ℕ → ℕ
  cap : ℕ → ℕ
  env : ℕ → Transcript → Message → ℕ
  send : ∀ n h c, Circuit (width n + env n h c)
  report : ∀ n h c, Coord (env n h c) → Message × Message
  prepare : ∀ n, Transcript → Message → Circuit (width n)
  read : ∀ n, Transcript → Message → Circuit (width n)
  opening : ∀ n, Transcript → Message → Coord (width n) → Fin (m n) → Bool × Message
  accept : ∀ n, Transcript → Message → Coord (width n) → Bool

variable {m : ℕ → ℕ}

/-- One cap bounds the ancillas, sweep count, enabled locations
and classical reply lengths. The physical bound below also charges disabled
locations. Preparation and readout have polynomial cost in the query size. -/
structure Uniform (A : Sender m) : Prop where
  width : Generated A.width
  cap : Generated A.cap
  env : ∀ n h c, A.env n h c ≤ A.cap n
  sweeps : ∀ n h c, (A.send n h c).depth ≤ A.cap n
  enabled : ∀ n h c, activeCount (A.send n h c) ≤ A.cap n
  length : ∀ n h c i, (A.report n h c i).1.length ≤ A.cap n ∧
    (A.report n h c i).2.length ≤ A.cap n
  send : ∀ {X : Type} {r n : X → ℕ} {u c : X → Word} {h : X → Transcript},
    Request r u n h c →
    Computes r u (digits fun x => A.env (n x) (h x) (c x)) ∧
    Indexed r u (fun x => A.send (n x) (h x) (c x))
  report : ∀ {X : Type} {r n : X → ℕ} {u c : X → Word} {h : X → Transcript}
    (i : ∀ x, Coord (A.env (n x) (h x) (c x))),
    Request r u n h c → Computes r u (fun x => desc (i x)) →
    Computes r u (fun x => (A.report (n x) (h x) (c x) (i x)).1) ∧
    Computes r u (fun x => (A.report (n x) (h x) (c x) (i x)).2)
  prepare : ∀ {X : Type} {r n : X → ℕ} {u c : X → Word} {h : X → Transcript},
    Request r u n h c → Indexed r u (fun x => A.prepare (n x) (h x) (c x))
  read : ∀ {X : Type} {r n : X → ℕ} {u c : X → Word} {h : X → Transcript},
    Request r u n h c → Indexed r u (fun x => A.read (n x) (h x) (c x))
  opening : ∀ {X : Type} {r n : X → ℕ} {u c : X → Word} {h : X → Transcript}
    (i : ∀ x, Coord (A.width (n x))) (j : ∀ x, Fin (m (n x))),
    Request r u n h c → Computes r u (fun x => desc (i x)) →
    Computes r u (digits fun x => (j x).val) →
    Computes r u (fun x => [(A.opening (n x) (h x) (c x) (i x) (j x)).1]) ∧
    Computes r u (fun x => (A.opening (n x) (h x) (c x) (i x) (j x)).2)
  accept : ∀ {X : Type} {r n : X → ℕ} {u c : X → Word} {h : X → Transcript}
    (i : ∀ x, Coord (A.width (n x))),
    Request r u n h c → Computes r u (fun x => desc (i x)) →
    Computes r u (fun x => [A.accept (n x) (h x) (c x) (i x)])

def Sender.compile (A : Sender m) : StringCommitment.Sender m where
  width := A.width
  cap := A.cap
  send n h c := ⟨A.env n h c,(A.send n h c).word⟩
  report := A.report
  prepare n h c := (A.prepare n h c).word
  read n h c := (A.read n h c).word
  opening := A.opening
  accept := A.accept

def install (A : StringCommitment.Sender m) : Sender m where
  width := A.width
  cap := A.cap
  env n h c := (A.send n h c).env
  send n h c := sequence (A.send n h c).steps
  report := A.report
  prepare n h c := sequence (A.prepare n h c)
  read n h c := sequence (A.read n h c)
  opening := A.opening
  accept := A.accept

@[simp] theorem compile_install (A : StringCommitment.Sender m) : (install A).compile = A := by
  cases A
  simp only [install,Sender.compile,sequence_word]
  congr 1
  funext n h c
  rw [sequence_word]

variable {A : Sender m}

theorem Uniform.compile (a : Uniform A) : StringCommitment.Uniform A.compile := by
  refine ⟨a.width,a.cap,a.env,?_,a.length,?_,a.report,?_,?_,a.opening,a.accept⟩
  · intro n h c
    exact (activeCount_eq _).symm.le.trans (a.enabled n h c)
  · intro Y R n v c h req
    obtain ⟨env,gate⟩ := a.send req
    have Q := plus req.fit (a.width.get req.fit req.security) env
    have F : VerifierInputBlock.Fields R v
        (fun x => (A.compile.send (n x) (h x) (c x)).description) :=
      ⟨Q,gate.code req.fit Q,literal req.fit [false],literal req.fit [false]⟩
    exact F.bytes req.fit
  · intro Y R n v c h req
    exact (a.prepare req).code req.fit (a.width.get req.fit req.security)
  · intro Y R n v c h req
    exact (a.read req).code req.fit (a.width.get req.fit req.security)

theorem uniform_install {B : StringCommitment.Sender m} (b : StringCommitment.Uniform B) :
    Uniform (install B) := by
  refine ⟨b.width,b.cap,b.env,b.steps,?_,b.length,?_,b.report,?_,?_,b.opening,b.accept⟩
  · intro n h c
    rw [activeCount_eq]
    change (sequence (B.send n h c).steps).word.length ≤ B.cap n
    rw [sequence_word]
    exact b.steps n h c
  · intro Y R n v c h req
    let L := fun i => B.send (n i) (h i) (c i)
    have F := VerifierInputBlock.typed req.fit (b.send req)
      (b := fun i => (L i).description) (fun _ => GateStream.decode_encode _)
    have W := b.width.get req.fit req.security
    have E : Computes R v (digits fun i => (L i).env) :=
      WordAlgorithmSum.numEq (WordAlgorithmSub.minus req.fit F.qubits W)
        (fun _ => Nat.add_sub_cancel_left _ _)
    exact ⟨E,indexed_sequence (w := fun i => (L i).steps) req.fit F.forward⟩
  · intro Y R n v c h req
    exact indexed_sequence req.fit (b.prepare req)
  · intro Y R n v c h req
    exact indexed_sequence req.fit (b.read req)

/-- A bound for every transcript and every classical control, including
those that occur with probability zero. -/
theorem Uniform.send_cost (a : Uniform A) :
    ∃ K l : ℕ, ∀ n h c, (A.send n h c).size ≤ K*(n+1)^l := by
  have h := ArgumentImplementationJobs.unary_room id
  have cap := WordAlgorithmJoin.size h a.cap
  have width := WordAlgorithmJoin.size h a.width
  obtain ⟨K,l,cost⟩ := cap.mul ((const id 10).mul (((width.add cap).add (const id 1)).pow 3))
  refine ⟨K,l,fun n t c => (A.send n t c).size_le.trans (le_trans ?_ (cost n))⟩
  exact Nat.mul_le_mul (a.sweeps n t c)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ
      (Nat.add_le_add_left (a.env n t c) _)) 3))

theorem Uniform.terminal_cost (a : Uniform A)
    {n : X → ℕ} {c : X → Word} {h : X → Transcript} (req : Request r u n h c) :
    Poly r (fun x => (A.prepare (n x) (h x) (c x)).size + (A.read (n x) (h x) (c x)).size) := by
  have W := a.width.get req.fit req.security
  exact (size_polynomial (C := fun x => A.prepare (n x) (h x) (c x))
    req.fit W (a.prepare req).depth).add
    (size_polynomial (C := fun x => A.read (n x) (h x) (c x)) req.fit W (a.read req).depth)

end OwfCommit.CircuitStringCommitment
