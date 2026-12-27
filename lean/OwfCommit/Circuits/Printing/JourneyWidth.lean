import OwfCommit.Circuits.Printing.JourneyBound
import OwfCommit.Circuits.Ancillas.GraphCostTrace
import OwfCommit.Circuits.Ancillas.SourceCost

/-!
# A polynomial window for the public graph requests

The width applies to any prefix with bounded messages. The statement
must be generated, but the public history need not be accepting or
even consistent. Only a binary header for the private dimension is
encoded, including when the number of retained qubits is zero.
-/
namespace OwfCommit.PrintedCircuit.Static.Window.Station

open ArgumentReduction RelationExecution HamiltonianProtocol
open SharedOpeningProgram (Query)
open SharedOpening (controlCodec)
open NPRowCodec (encodeNat encodeNat_length encodeTranscript)
open NPCodecBounds (addressWidth addressWidth_polynomial)
open SequentialSoundness (logSquaredRounds)
open WordAlgorithmGrowth

open private OwfCommit.SharedOpeningProgram.Query.edgeWord from OwfCommit.Model.SharedOpeningProgram

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 2900

private theorem binary {i j : ℕ} (h : i ≤ j) : Nat.clog 2 (i+1) ≤ Nat.clog 2 (j+1) :=
  Nat.clog_le_of_le_pow ((Nat.succ_le_succ h).trans (Nat.le_pow_clog Nat.one_lt_two _))

private theorem dimension {d k : ℕ} (h : d ≤ 2^k) : Nat.clog 2 (d+1) ≤ k+1 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_succ]
  have : 0 < 2^k := Nat.pow_pos (by decide)
  omega

private theorem coordinate {v : ℕ} (j : Fin v) : (encodeNat j.val).length ≤ 2*v+1 := by
  rw [encodeNat_length]
  have : Nat.clog 2 (j.val+1) ≤ v :=
    Nat.clog_le_of_le_pow ((Nat.succ_le_of_lt j.isLt).trans (Nat.lt_pow_self Nat.one_lt_two).le)
  omega

private theorem edge_size {v h : ℕ} (e : Edge v) (hv : v ≤ h) :
    (OwfCommit.SharedOpeningProgram.Query.edgeWord e).length ≤ 4*h+2 := by
  rw [OwfCommit.SharedOpeningProgram.Query.edgeWord,List.length_append]
  have l := coordinate e.val.1
  have r := coordinate e.val.2
  omega

variable {R : Relation} {K : ReductionModel} (A : Station R)
    (D : WitnessPreservingReduction K R) (P : BitProtocol) (U : ℕ → ℕ)

private def rowWidth (n : ℕ) : ℕ :=
  addressWidth (A.first.install.width n) (A.install.vertices D n) (logSquaredRounds n)
    (A.first.data n + 1) (P.rounds n) (U n) (U n)

private theorem row_poly (p : Poly id P.rounds) (u : Poly id U) :
    Poly id (rowWidth A D P U) := by
  have rep : Poly id logSquaredRounds := ⟨1,2,fun i => by
    rw [one_mul]
    exact SequentialSoundness.logSquaredRounds_le i⟩
  have data : Poly id A.first.data := A.first.install.data_poly
  exact addressWidth_polynomial A.first.install.width_poly (A.install.vertices_poly D)
    rep (data.add (const id 1)) p u u

private theorem row_size (n : ℕ) (z : FalseSample R) (hz : z ∈ (A.strategy.generate n).support)
    (j : ℕ) (t : Commitments (D.target n z.statement).vertices) (c : Message) (d : ℕ)
    (hj : j ≤ logSquaredRounds n) (ht : ∀ e, Narrow P n (U n) (t e))
    (hc : c.length ≤ U n) (hd : d ≤ 2^A.first.data n) :
    (NPRowCodec.encode controlCodec
      ⟨z.statement,D.target n z.statement,j,t,c,d⟩).length ≤ rowWidth A D P U n := by
  rw [A.generated] at hz
  have statement : z.statement.length ≤ A.first.install.width n :=
    (A.install.generated D n z hz).1
  have graph := (A.install.bounds D n z hz).1
  have vertices := binary graph
  have repetitions := binary hj
  have bits := dimension hd
  refine (NPRowCodec.encode_bound controlCodec
    ⟨z.statement,D.target n z.statement,j,t,c,d⟩ (P.rounds n) (U n)
    (fun e => (ht e).1) (fun e => (ht e).2)).trans ?_
  simp only [rowWidth,addressWidth,controlCodec,id_eq]
  gcongr

private def extra (n : ℕ) := 2*(P.rounds n+1)+1 + P.rounds n*(4*U n+2)

private theorem current (n : ℕ) (t : Transcript) (h : Narrow P n (U n) t) :
    (encodeTranscript t).length ≤ extra P U n := by
  refine (NPRowCodec.transcript_bound t _ _ h.1 h.2).trans ?_
  have : Nat.clog 2 (P.rounds n+1) ≤ P.rounds n+1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_self Nat.one_lt_two).le
  unfold extra
  omega

/-- The same strict bound covers initialization, every message request
and the final challenge at each repetition. -/
theorem request_bound (p : Poly id P.rounds) (u : Poly id U) :
    ∃ L, Poly id L ∧ A.RequestBound D P U L := by
  let L := fun n => n + rowWidth A D P U n + 4*A.install.vertices D n + extra P U n + 6
  have one := const (id : ℕ → ℕ) 1
  have two := const (id : ℕ → ℕ) 2
  have four := const (id : ℕ → ℕ) 4
  have tr : Poly id (extra P U) :=
    ((two.mul (p.add one)).add one).add (p.mul ((four.mul u).add two))
  have poly : Poly id L :=
    ((((self id).add (row_poly A D P U p u)).add (four.mul (A.install.vertices_poly D))).add tr).add
      (const id 6)
  refine ⟨L,poly,?_,?_,?_⟩
  · intro n z hz
    have row := row_size A D P U n z hz 0 (fun _ => []) [] 0 (Nat.zero_le _)
      (fun _ => ⟨Nat.zero_le _,by simp [NPCodecBounds.Fits]⟩)
      (Nat.zero_le _) (Nat.zero_le _)
    simp only [Query.encode,GateStream.unary,List.length_append,List.length_cons,
      List.length_replicate,List.length_nil,L]
    omega
  · intro n z hz
    dsimp only
    intro j e earlier t c hj hb ht hc
    have row := row_size A D P U n z hz j earlier c _ hj.le hb hc le_rfl
    have trSize := current P U n t ht
    rw [A.generated] at hz
    have edge := edge_size e (A.install.bounds D n z hz).1
    simp only [Query.encode,GateStream.unary,List.length_append,List.length_cons,
      List.length_replicate,List.length_nil,L]
    omega
  · intro n z hz
    dsimp only
    intro j t b c hj ht hc
    have row := row_size A D P U n z hz j t c _ hj.le ht hc le_rfl
    simp only [Query.encode,GateStream.unary,List.length_append,List.length_cons,
      List.length_replicate,List.length_nil,L]
    omega

end
end OwfCommit.PrintedCircuit.Static.Window.Station
