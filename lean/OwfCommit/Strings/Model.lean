import OwfCommit.Arguments.Initialization.Launch
import OwfCommit.Opening.TerminalCircuit.Uniform
import OwfCommit.Strings.Opening

/-!
# Adaptive senders for sequential bit commitments

The classical controller uses the security parameter, the transcript so far
and a private word to select a circuit. The circuit acts on the register
retained across sessions. Its measured output determines both the outgoing
message and the next private word.

The reduction runs the sessions preceding a sampled position locally,
interacts with the bit receiver there, and simulates the remaining sessions.
-/
namespace OwfCommit.StringCommitment

open StackProgramCode StackProgramUnary WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits)
open WordAlgorithmHistory (History)
open WordAlgorithmSlice (joinWords)
open WordAlgorithmTrace (record)
open VerifierInputWalk (Steps)
open VerifierInputList (Commands)
open TerminalCircuitArm (Coord desc)
open GateStream (unary rawStep)
open ArgumentImplementationCode (Block)
open ProverInitializationScript (Script)
open ProverInitializationCoins (fair)
open ProverInitializationSend (Reply)
open FiniteGateSet (basis)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 2000

/-- One clocked classical routine reads the delimited unary encoding of
`n` and writes exactly `w n` ones. A polynomial upper bound alone gives
no algorithm for this output. -/
abbrev Generated (w : ℕ → ℕ) := Computes id unary (digits w)

/-- Operations needed to simulate the honest bit receiver. The round count
is positive, both the round count and tape length are generated uniformly,
and the reply length bound covers every tape, history and incoming message. -/
structure Public (P : BitProtocol) : Prop where
  rounds : Generated P.rounds
  coins : Generated P.receiverCoins
  positive : ∀ n, 0 < P.rounds n
  bounded : ∃ C k : ℕ, ∀ n r t a, (P.reply n r t a).length ≤ C*(n+1)^k
  reply : ∀ {X : Type} {r n : X → ℕ} {u v : X → Word} {h : X → Transcript}
    {s : ∀ i, Bits (P.receiverCoins (n i))},
    Fits r u → Computes r u (digits n) → History r u h → Computes r u v →
    Computes r u (fun i => List.ofFn (s i)) →
    Computes r u (fun i => P.reply (n i) (s i) (h i) (v i))
  verify : ∀ {X : Type} {r n : X → ℕ} {u v : X → Word} {h : X → Transcript} {b : X → Bool},
    Fits r u → Computes r u (digits n) → History r u h →
    Computes r u (fun i => [b i]) → Computes r u v →
    Computes r u (fun i => [P.verify (n i) (h i) (b i) (v i)])

/-- A sender with one initially blank register. The first call may prepare
a private state. At opening time all bit and witness labels refer to the
same basis vector, and one continuation tests the joint state. -/
structure Sender (m : ℕ → ℕ) where
  width : ℕ → ℕ
  cap : ℕ → ℕ
  send : ∀ n, Transcript → Message → Block (width n)
  report : ∀ n h c, Coord (send n h c).env → Message × Message
  prepare : ∀ n, Transcript → Message → Steps (width n)
  read : ∀ n, Transcript → Message → Steps (width n)
  opening : ∀ n, Transcript → Message → Coord (width n) → Fin (m n) → Bool × Message
  accept : ∀ n, Transcript → Message → Coord (width n) → Bool

variable {m : ℕ → ℕ}

/-- The parameter, public history and private control word can all be
recovered uniformly from the same polynomially bounded input. -/
structure Request {X : Type} (r : X → ℕ) (u : X → Word)
    (n : X → ℕ) (h : X → Transcript) (c : X → Message) : Prop where
  fit : Fits r u
  security : Computes r u (digits n)
  trace : History r u h
  control : Computes r u c

/-- Uniform generation of the sender's individual commands. One bound
covers the environment, the send circuit and both reported words.
Opening labels must be computable at every supplied valid index.
Generating the total number of sessions is a separate condition. -/
structure Uniform (A : Sender m) : Prop where
  width : Generated A.width
  cap : Generated A.cap
  env : ∀ n h c, (A.send n h c).env ≤ A.cap n
  steps : ∀ n h c, (A.send n h c).steps.length ≤ A.cap n
  length : ∀ n h c i, (A.report n h c i).1.length ≤ A.cap n ∧
    (A.report n h c i).2.length ≤ A.cap n
  send : ∀ {X : Type} {r n : X → ℕ} {u c : X → Word} {h : X → Transcript},
    Request r u n h c → Computes r u (fun x => (A.send (n x) (h x) (c x)).encode)
  report : ∀ {X : Type} {r n : X → ℕ} {u c : X → Word} {h : X → Transcript}
    (i : ∀ x, Coord (A.send (n x) (h x) (c x)).env),
    Request r u n h c → Computes r u (fun x => desc (i x)) →
    Computes r u (fun x => (A.report (n x) (h x) (c x) (i x)).1) ∧
    Computes r u (fun x => (A.report (n x) (h x) (c x) (i x)).2)
  prepare : ∀ {X : Type} {r n : X → ℕ} {u c : X → Word} {h : X → Transcript},
    Request r u n h c → Commands r u (fun x => (A.prepare (n x) (h x) (c x)).map rawStep)
  read : ∀ {X : Type} {r n : X → ℕ} {u c : X → Word} {h : X → Transcript},
    Request r u n h c → Commands r u (fun x => (A.read (n x) (h x) (c x)).map rawStep)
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

noncomputable section

abbrev Row := Transcript × Message
def save (x : Row) : Message := joinWords (record x.1) x.2
def pack (j : ℕ) (x : Row) : Message := joinWords (digits id j) (save x)
/-- Number of fair bits used to choose a position. The range has size
at least `m + 1`, including the single padding outcome when `m = 0`. -/
def indexWidth (m : ℕ) := Nat.clog 2 (m+1)

variable (P : BitProtocol) (A : Sender m) (n : ℕ)

/-- The block of the global transcript belonging to session `i`,
with sessions numbered from zero. -/
def slot (i : ℕ) (h : Transcript) : Transcript :=
  (h.drop (i*P.rounds n)).take (P.rounds n)

def space := A.cap n + P.receiverCoins n + indexWidth (m n)

local notation "S" => Script (2^A.width n) (space P A n)

/-- Use the measured send operation on the complete history. -/
def issue (h : Transcript) (c : Message) : S (Message × Message) :=
  Script.call _ (A.send n h c).word (A.report n h c)

def add (r : Bits (P.receiverCoins n)) (t : Transcript) (z : Message × Message) : Row :=
  (t ++ [(z.1,P.reply n r t z.1)],z.2)

def turn (h : Transcript) (r : Bits (P.receiverCoins n)) (_ : ℕ) (x : Row) : S Row :=
  (issue P A n (h ++ x.1) x.2).map (add P n r x.1)

def rounds (h : Transcript) (r : Bits (P.receiverCoins n)) (x : Row) (l : ℕ) : S Row :=
  Script.loop 1 (turn P A n h r) x l

/-- A fresh independent receiver tape for each session. -/
def session (_ : ℕ) (x : Row) : S Row :=
  (fair _ _ (P.receiverCoins n)).bind 1 fun r =>
    (rounds P A n x.1 r ([],x.2) (P.rounds n)).map fun y => (x.1 ++ y.1,y.2)

/-- Script steps per simulated session. Draw a single receiver tape at
the start, then invoke the sender once per round. The cost of implementing
each step is separate. -/
def sessionSteps := 1 + P.rounds n
def many (x : Row) (l : ℕ) : S Row := Script.loop (sessionSteps P n) (session P A n) x l

def emit (j : ℕ) (x : Row) : S Reply :=
  (issue P A n x.1 x.2).map fun z => some (z.1,pack j (x.1,z.2))

def initial : Row := ([],[])

/-- Simulate `i` whole sessions before sending the first message of the
selected session. A padding index terminates with no outgoing message. -/
def simulatePrefixAndSend (i : ℕ) : S Reply :=
  if i < m n then
    ((many P A n initial i).limit (i * sessionSteps P n)).bind (m n * sessionSteps P n) (emit P A n i)
  else Script.pure none

/-- Choose a uniform index in the padded range before any interaction. -/
def samplePositionAndSend : S Reply :=
  (fair _ _ (indexWidth (m n))).bind 1 fun x => simulatePrefixAndSend P A n (basis _ x).val

def ticks (m : ℕ → ℕ) : ℕ := 1 + (m n * sessionSteps P n + 1)

def remaining {m : ℕ → ℕ} (i : ℕ) := m n - (i+1)
def rest (i : ℕ) (x : Row) (t : Transcript) : S Row :=
  many P A n (x.1 ++ t,x.2) (remaining (m := m) n i)

end
end OwfCommit.StringCommitment
