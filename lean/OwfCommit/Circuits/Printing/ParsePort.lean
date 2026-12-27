import OwfCommit.Circuits.Printing.Frame
import OwfCommit.Circuits.Ancillas.Back

/-!
# Reading clocked ports with and without a unary size prefix

Only the classical framing is at issue here. The round query already
encodes the public size and determines the private width. Its size
parameter need not be polynomially bounded by the bit length of the
query, since some fields are in binary.
-/
namespace OwfCommit.PrintedCircuit.Static

open CircuitDefer (Queries)
open WordAlgorithmGrowth (Poly self)
open WordAlgorithmCalc (Computes Fits identity)
open WordAlgorithmJoin (digits)
open WordAlgorithmPair (pair head tail)
open WordAlgorithmFlush (fits_of_computes)
open CircuitAdaptiveSource (request)
open AdaptiveVerifier (input fits)
open CircuitRoundSize (query_size query_qubits)
open TranscriptCircuit (query_only)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 340000

variable {X : Type} {r a : X → ℕ} {u : X → Message}

/--
The request fits its public clock and reveals that clock. Its boundary can
also be recovered after appending a measurement record of any polynomially
bounded length.
-/
structure Parsed (r : X → ℕ) (u : X → Message) : Prop where
  fits : Fits r u
  clock : Computes r u (digits r)
  read : ∀ a : X → ℕ, Poly r a → Computes (fun i : Queries a => r i.1)
    (appended u a) (fun i => u i.1)

theorem parsed_frame (I : Fits r u) : Parsed r (frame r u) :=
  ⟨(framed I).fits,head (framed I).fits,(framed I).read⟩

theorem parsed_source : Parsed id request :=
  ⟨source_framed.fits,CircuitFreshSource.Source.request_size,source_framed.read⟩

theorem Parsed.suffix (I : Parsed r u) (h : Poly r a) :
    Computes (fun i : Queries a => r i.1) (appended u a) (fun i => List.ofFn i.2) := by
  have F := appended_fit I.fits h
  have R := I.read a h
  have N := R.seq (WordAlgorithmLength.length (fits_of_computes R F))
  apply (WordAlgorithmSlice.drop F (identity _ _) N).output
  intro i
  exact List.drop_left ..

/--
Recover the public clock and the request boundary for each verifier query
that satisfies the input guard.
-/
theorem parsed_query (c k : ℕ) :
    Parsed (AdaptiveVerifier.size (c := c) (k := k)) input ∧
      Computes (AdaptiveVerifier.size (c := c) (k := k)) input (digits AdaptiveVerifier.width) := by
  have F := fits c k
  have Z : Computes (AdaptiveVerifier.size (c := c) (k := k)) input
      (fun x => x.val.encode ++ []) := (identity _ _).output (fun _ => (List.append_nil _).symm)
  refine ⟨⟨F,query_size F Z (self _),?_⟩,query_qubits F Z⟩
  intro m T
  exact query_only (appended_fit F T) (identity _ _)

end OwfCommit.PrintedCircuit.Static
