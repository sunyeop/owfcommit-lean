import OwfCommit.Circuits.Ancillas.Participant
import OwfCommit.Circuits.Ancillas.Prepare

/-!
# Installing a participant with fresh work qubits

The source and every later request use the same fixed retained width.
The query determines the remaining width and forward gate list. The
gate printer and the reader see the same bounded prefix even when a
measurement outcome has been appended to a long request.
-/
namespace OwfCommit.CircuitFreshParticipant.Family

open AdaptiveSender (Input input fits limit limit_computes)
open CircuitDefer (packet)
open FreshAncilla (port source_output call_packet)
open CircuitModel (Interface machine)
open CircuitModel.Network (read_output gates_output)
open WordAlgorithmPair (pack)
open WordAlgorithmCalc (Computes)
open WordAlgorithmJoin (number)
open WordAlgorithmFlush (fits_of_computes)
open CircuitBitPrefix (BitFrame)
open GateStream (encode decode_encode decode_size)
open StackProgramCompose (Outputs)
open UniformWordMachine (Machine)
open SharedOpeningProgram (Hardware)
open SenderMachine (Query)

noncomputable section
set_option maxHeartbeats 840000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false

variable (A : Family)

def payload (n : ℕ) (w : Message) :=
  let v := encode (packet (A.program n w))
  if w.take 2 = [false,false] then pack (A.data n) v else v

theorem generate :
    Computes Input.n input (fun x : A.Domain => A.payload x.n x.w) := by
  have F := fits A.coefficient A.degree
  have W : Computes Input.n input (fun x : A.Domain => x.w) :=
    WordAlgorithmPair.tail (a := Input.n) (v := Input.w) F
  have T := WordAlgorithmEqual.words F (WordAlgorithmSlice.take F W (number F 2))
    (WordAlgorithmRelease.literal F [false,false])
  have G := A.uniform.bytes F
  exact WordAlgorithmPredicate.iteWord F T (WordAlgorithmPair.mk F A.retained G) G

theorem clip {f : ℕ → Message → Message}
    (g : Computes Input.n input (fun x : A.Domain => f x.n x.w)) (c k : ℕ) :
    ∃ M : Machine, ∀ n w, BitFrame c k n w →
      Outputs M n w (f n (A.atInput n w).w) := by
  obtain ⟨M,r⟩ := WordAlgorithmRelease.machine g (fits_of_computes g (fits _ _))
  exact CircuitBitPrefix.compile c k (limit_computes _ _) f
    ⟨M,fun n w h => r ⟨n,w,h⟩⟩

structure Installed (c k : ℕ) (I : Interface) : Prop where
  initial : ∀ n, I.source n = ⟨A.data n,port (A.operations n (Query.source n).encode)⟩
  load : ∀ n w, BitFrame c k n w → w.take 2 ≠ [false,false] →
    I.load n (2^A.data n) w = some (port (A.operations n w))
  read : ∀ n w, BitFrame c k n w → I.read n w = A.answer n w

theorem front (n : ℕ) (w : Message) : (A.atInput n w).w.take 2 = w.take 2 := by
  rw [atInput,List.take_take,min_eq_left]
  unfold limit
  omega

theorem install (c k : ℕ) : ∃ M : Hardware, A.Installed c k (machine M) := by
  obtain ⟨G,hg⟩ := A.clip A.generate c k
  obtain ⟨O,ho⟩ := A.clip (f := A.out)
    ((CircuitFeedforward.poly_iff (fits _ _)).mp A.reader) c k
  let M : Hardware := ⟨G,O⟩
  refine ⟨M,?_,?_,fun n w f => read_output (M := M) (ho n w f)⟩
  · intro n
    apply source_output
    have z := hg n _ (BitFrame.source c k n)
    rw [payload,A.front,ite_eq_left (by rfl)] at z
    exact z
  · intro n w h e
    have z := hg n w h
    simp only [payload,A.front,ite_eq_right e] at z
    obtain ⟨em,len⟩ := gates_output (M := M) z
    have bd : ∀ u, CircuitModel.emitted M n w = some u → u.length ≤ M.gates.fuel n := by
      intro u a
      rw [em] at a
      cases a
      exact len
    rw [← CircuitModel.call_machine M n _ w _ bd,em]
    exact call_packet (A.operations n w) _ ((decode_size (decode_encode _)).trans len)

end
end OwfCommit.CircuitFreshParticipant.Family
