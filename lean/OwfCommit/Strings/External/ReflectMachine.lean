import OwfCommit.Strings.External.ReflectBase
import OwfCommit.Strings.Issue
import OwfCommit.Opening.TerminalCircuit.Emit
import OwfCommit.Arguments.Implementation.Fork

/-!
# A reversible evaluator for the sender's acceptance bit

The fixed classical header contains a unary public size, the transcript
and the sender's control. It contains neither a length nor a position of
the committed string. The evaluator is released once on the domain of
all such headers and all possible quantum basis addresses.
-/
namespace OwfCommit.LengthReflect

open StringCommitment (Sender Row Request Uniform save)
open TerminalCircuitArm (Arm Coord desc)
open TerminalCircuitMarker (Ready)
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmJoin (digits number)
open WordAlgorithmPair (pack pair)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmRelease (literal)
open UniformWordMachine (Machine)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000
set_option maxRecDepth 2600

variable {m : ℕ → ℕ}

def marker (A : Sender m) (n : ℕ) (x : Row) : Arm (A.width n) where
  q := A.width n
  spare := 0
  flags := 1
  input := Function.Embedding.refl _
  blank := by simp
  full := []
  mark i _ := A.accept n x.1 x.2 i
  turn := []
  read := A.read n x.1 x.2
  label _ := []
  accept _ _ := false

abbrev Domain := ℕ × Row

def message (n : ℕ) (x : Row) : Message := pack n (save x)
def header (n : ℕ) (x : Row) := TerminalCircuitRelease.header (message n x)

def source (y : Domain) := message y.1 y.2
def scale (y : Domain) := (source y).length
def tests (A : Sender m) (y : Domain) := marker A y.1 y.2

theorem fit : Fits scale source := WordAlgorithmGrowth.self scale

theorem request :
    Request scale source Prod.fst (fun y => y.2.1) (fun y => y.2.2) := by
  have F : Fits scale (pair Prod.fst (fun y : Domain => save y.2)) := fit
  have S := WordAlgorithmPair.tail F
  have G := WordAlgorithmSlice.split
    (u := fun y : Domain => WordAlgorithmTrace.record y.2.1)
    (v := fun y : Domain => y.2.2) (fits_of_computes S F)
  exact ⟨fit,WordAlgorithmPair.head F,S.seq G.1,S.seq G.2⟩

theorem message_computed {X : Type} {r n : X → ℕ} {u : X → Message} (x : X → Row)
    (Q : Request r u n (fun y => (x y).1) (fun y => (x y).2)) :
    Computes r u (fun y => message (n y) (x y)) :=
  WordAlgorithmPair.mk Q.fit Q.security
    (WordAlgorithmSlice.join Q.fit Q.trace Q.control)

variable {A : Sender m}

theorem generated (a : Uniform A) :
    TerminalCircuitUniform.Generated (p := fun y => A.width y.1) scale source (tests A) := by
  have em := ArgumentImplementationFork.empty fit
  refine ⟨a.width.get fit request.security,number fit 0,number fit 1,em,em,a.read request,
    ?_,?_,?_⟩
  · intro Y s w z F U Z
    have Q : Request (scale ∘ s) w (fun y => (s y).1)
        (fun y => (s y).2.1) (fun y => (s y).2.2) :=
      ⟨F,U.seq (request.security.restrict s),U.seq (request.trace.restrict s),
        U.seq (request.control.restrict s)⟩
    apply (a.accept z Q Z).output
    intro y
    simp [tests,marker,List.ofFn_succ]
  · intro Y s w z F _ _
    exact literal F []
  · intro Y s w z b F _ _ _
    exact literal F [false]

theorem machine (a : Uniform A) :
    ∃ M : Machine, ∀ n x, Ready (marker A n x) M (header n x) := by
  obtain ⟨M,h⟩ := TerminalCircuitRelease.issue (tests A) fit (generated a) (fun _ => le_rfl)
  exact ⟨M,fun n x => h (n,x)⟩

end
end OwfCommit.LengthReflect
