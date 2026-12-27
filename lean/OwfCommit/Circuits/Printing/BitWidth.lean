import OwfCommit.Circuits.Printing.FullReadout
import OwfCommit.Circuits.Printing.Widths

/-!
# Query lengths along the actual commitment process

At each successful send the measured row bounds both the message and the
next control. The receiver bound applies on the resulting history for
every tape. At the end all basis labels fit in the same polynomial window,
without requiring a measurement of the opening register.
-/
namespace OwfCommit.PrintedCircuit.Static.Window.FixedBit

open NativeSenderOpening
open SenderMachine (Query)
open NPRowCodec (encodeNat encodeNat_length transcript_bound)
open WordAlgorithmGrowth (Poly self const)
open CircuitStandard (width_iff)
open CircuitInverter (sized_iff)
open private OwfCommit.SenderMachine.Query.payload from OwfCommit.Model.SenderMachine

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 660000
set_option maxRecDepth 3200

structure Short (A : FixedBit) (P : BitProtocol) (L : ℕ → ℕ) : Prop where
  send : ∀ n live j (p : Position (A.full n) P n),
    Reached (A.full n) P n live j p → j < P.rounds n →
      (Query.send n j p.transcript p.control).encode.length < L n
  prepare : ∀ n live (p : Position (A.full n) P n),
    Reached (A.full n) P n live (P.rounds n) p →
      (Query.prepare n p.transcript p.control).encode.length < L n
  read : ∀ n live (p : Position (A.full n) P n),
    Reached (A.full n) P n live (P.rounds n) p →
      (Query.read n p.transcript p.control).encode.length < L n
  label : ∀ n live (p : Position (A.full n) P n),
    Reached (A.full n) P n live (P.rounds n) p →
    ∀ i, i < 2^A.first.data n →
      ((Query.label n p.transcript p.control).encode ++ encodeNat i).length < L n

variable (A : FixedBit) (P : BitProtocol)

private theorem reached_sizes {U V : ℕ → ℕ} (r : Responses P U) (b : SizeBound A.later V)
    {n live j} {p : Position (A.full n) P n} (h : Reached (A.full n) P n live j p) :
    p.transcript.length = j ∧ List.length (α := Bool) p.control ≤ V n ∧
      ∀ e ∈ p.transcript, e.1.length ≤ V n + U n ∧ e.2.length ≤ V n + U n := by
  induction h with
  | start => exact ⟨rfl, Nat.zero_le _, fun _ e => by cases e⟩
  | @next j p z _ i _ arrival ih =>
    let C := A.full n
    change reply C P n live p (NativeSenderOpening.report C P n p j i) = some z at arrival
    cases sent : (C.send j p.transcript p.control).report i with
    | none =>
      simp only [NativeSenderOpening.report, sent, Option.map_none, reply, reduceCtorEq] at arrival
    | some pair =>
      obtain ⟨m,c⟩ := pair
      let x := A.later.clip n (Query.send n j p.transcript p.control).encode
      have bounds : m.length ≤ V n ∧ List.length (α := Bool) c ≤ V n :=
        b.report x (A.later.label x i) m c sent
      simp only [NativeSenderOpening.report, sent, Option.map_some, reply] at arrival
      split at arrival
      · cases Option.some.inj arrival
        refine ⟨?_,bounds.2,?_⟩
        · simp only [exchange,List.length_append,List.length_cons,List.length_nil,ih.1]
        · intro e mem
          change e ∈ p.transcript ++ [(m,P.reply n p.tape p.transcript m)] at mem
          rcases List.mem_append.mp mem with old | last
          · exact ih.2.2 e old
          · obtain rfl := List.mem_singleton.mp last
            exact ⟨bounds.1.trans (Nat.le_add_right ..),(r n _ _ _).trans (Nat.le_add_left ..)⟩
      · contradiction

private theorem common_size {U V : ℕ → ℕ} (r : Responses P U) (b : SizeBound A.later V)
    {n live j} {p : Position (A.full n) P n}
    (h : Reached (A.full n) P n live j p) (jle : j ≤ P.rounds n) :
    (OwfCommit.SenderMachine.Query.payload n p.transcript p.control).length ≤
      n + 2*P.rounds n + P.rounds n*(4*(V n + U n)+2) + 2*(V n + U n) + 3 := by
  obtain ⟨count,ctrl,fit⟩ := A.reached_sizes P r b h
  have H := transcript_bound p.transcript (P.rounds n) (V n + U n) (count.le.trans jle) fit
  have C : Nat.clog 2 (P.rounds n+1) ≤ P.rounds n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
  simp only [OwfCommit.SenderMachine.Query.payload, GateStream.unary, List.length_append,
    List.length_replicate, List.length_cons, List.length_nil, GraphWire.frame_length]
  omega

theorem short {U : ℕ → ℕ} (p : Poly id P.rounds) (u : Poly id U) (r : Responses P U) :
    ∃ L, Poly id L ∧ A.Short P L := by
  obtain ⟨V,v,b⟩ := A.later.width_bound
  have d : Poly id A.first.data := WordAlgorithmJoin.size
    (WordAlgorithmJoin.fit.mpr (self id)) ((sized_iff _).mp ((width_iff _).mp A.first.data_width))
  let L (n : ℕ) := n + 4*P.rounds n + P.rounds n*(4*(V n + U n)+2) +
    2*(V n + U n) + 2*A.first.data n + 8
  have poly : Poly id L := by
    have a := p.mul (((const id 4).mul (v.add u)).add (const id 2))
    have e := ((self id).add ((const id 4).mul p)).add a
    exact ((e.add ((const id 2).mul (v.add u))).add ((const id 2).mul d)).add (const id 8)
  refine ⟨L,poly,?_,?_,?_,?_⟩
  · intro n live j z h lt
    have H := A.common_size P r b h lt.le
    have c : Nat.clog 2 (j+1) ≤ j := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
    simp only [Query.encode,List.length_cons,List.length_append,encodeNat_length,L]
    omega
  · intro n live z h
    have H := A.common_size P r b h le_rfl
    simp only [Query.encode,List.length_cons,L]
    omega
  · intro n live z h
    have H := A.common_size P r b h le_rfl
    simp only [Query.encode,List.length_cons,L]
    omega
  · intro n live z h i hi
    have H := A.common_size P r b h le_rfl
    have c : Nat.clog 2 (i+1) ≤ A.first.data n := Nat.clog_le_of_le_pow hi
    simp only [Query.encode,List.length_append,List.length_cons,encodeNat_length,L]
    omega

end
end OwfCommit.PrintedCircuit.Static.Window.FixedBit
