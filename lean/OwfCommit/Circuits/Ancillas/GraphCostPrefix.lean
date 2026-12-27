import OwfCommit.Circuits.Ancillas.GraphCost
import OwfCommit.Circuits.Ancillas.Graph

/-!
# Cost and surviving memory at every scheduled prefix

The cost log is not visible to the prover. Erasing it leaves exactly
the joint sample and surviving state of the installed device. Every
supported prefix extends to a supported full trace with the identical
initial sample. Failure has an empty continuation.
-/
namespace OwfCommit.CircuitFreshGraph

open CircuitInteractionCost (Trace Request Packets)
open CircuitAdaptiveGraph (paths Memory)
open PrefixExecution ArgumentReduction RelationExecution HamiltonianProtocol
open SequentialSoundness (logSquaredRounds)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 820000
set_option maxRecDepth 3000

namespace Shape

variable {X : Type} {a b : ℕ} (F : Process X) (start : Trace F.initial a)
  (step : ∀ j x, Trace (F.step j x) b)

theorem extend {k m : ℕ} (le : k ≤ m) (u : Option X × List Request)
    (hu : u ∈ (Trace.run F start step k).law.support) :
    ∃ y ∈ (Trace.run F start step m).law.support, ∃ tail, y.2 = u.2 ++ tail := by
  induction le with
  | refl => exact ⟨u,hu,[],(List.append_nil _).symm⟩
  | @step m _ ih =>
    obtain ⟨x,hx,v,hv⟩ := ih
    obtain ⟨z,hz⟩ := (Trace.advance F step m x.1).law.support_nonempty
    refine ⟨(z.1,x.2 ++ z.2),?_,v ++ z.2,by simp only [hv,List.append_assoc]⟩
    rw [Trace.run]
    exact (PMF.mem_support_bind_iff _ _ _).mpr
      ⟨x,hx,(PMF.mem_support_map_iff _ _ _).mpr ⟨z,hz,rfl⟩⟩

end Shape

namespace Prover

variable {K : ReductionModel} {R : Relation} (A : Prover R)
    (D : WitnessPreservingReduction K R) (P : BitProtocol)

abbrev PrefixRecord (R : Relation) := (FalseSample R × Option Memory) × List Request

/-- The graph port consumes the raw final work bits followed by the
classical record. The enabled gates depend only on that latter record. -/
theorem measured_charge (n : ℕ) (w : Message) (u : Fin (2^A.later.temporary n w))
    (r : Bits (A.later.history n w)) :
    let log := FreshAncilla.bits u r
    let i := (FreshAncilla.results (A.later.temporary n w) (A.later.history n w)).symm (u,r)
    let t := A.later.overhead (A.later.atInput n w) +
      AdaptiveVerifier.branch (A.later.operations n w) r + A.later.temporary n w +
      A.later.measured n w + A.later.readCharge n (w ++ List.ofFn log)
    (measured A.later n w).report i =
        SharedOpening.decodeReport (A.later.answer n (w ++ List.ofFn log)) ∧
      A.Charge n (.invoke (2^A.later.data n) w) t ∧ t ≤ A.later.allowance n := by
  dsimp only
  have eq : A.price n w (FreshAncilla.bits u r) =
      A.later.overhead (A.later.atInput n w) +
      AdaptiveVerifier.branch (A.later.operations n w) r + A.later.temporary n w +
      A.later.measured n w +
      A.later.readCharge n (w ++ List.ofFn (FreshAncilla.bits u r)) := by
    rw [price,CircuitFreshParticipant.Family.graphCharge,A.later.gateCharge_bits,
      List.length_ofFn]
  rw [← eq]
  refine ⟨?_,.invoke _ _ _,A.price_le n w _⟩
  exact FreshAncilla.report_result (A.later.operations n w) (A.later.ok n w)
    (SharedOpening.decodeReport ∘ observed A.later n w) u r

def prefixBranch (n k : ℕ) (s : FalseSample R) :
    Trace (paths D P A.strategy n s k)
      (1 + k*((edgeOrder (D.target n s.statement).vertices).length * P.rounds n + 1)) :=
  let x := s.statement
  let G := D.target n x
  let C := (machines R).prover A P n x G
  let init := (machines R).initialMemory A n x G s.prover
  let check := WireSoundness.verifier P n G
  Trace.run (C.process P n check init) (Trace.once init (.observe (first D n x)))
    (fun j u => (A.packets n x G).round C P n j check u) k

def prefixTrace (n k : ℕ) (le : k ≤ logSquaredRounds n) :
    Trace (history D P A.strategy n k) (A.count D P n) :=
  (Trace.once (A.strategy.generate n) .boot).supported
    (size := fun s => 1 + k*((edgeOrder (D.target n s.statement).vertices).length *
      P.rounds n + 1))
    (fun s => (A.prefixBranch D P n k s).map (fun ρ => (s,ρ)))
    (fun s hs => Nat.add_le_add_left (Nat.mul_le_mul le
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (A.bounds D n s hs).2.1) _)) _)

theorem prefix_target (n k : ℕ) (le : k ≤ logSquaredRounds n) :
    (A.prefixTrace D P n k le).law.map Prod.fst = history D P A.target.strategy n k :=
  (A.prefixTrace D P n k le).erase.trans (A.history_eq D P n k)

def acceptance (z : PrefixRecord R) : Record R := ((z.1.1,z.1.2.isSome),z.2)

theorem full_projection (n : ℕ) :
    (A.prefixTrace D P n (logSquaredRounds n) le_rfl).law.map acceptance =
      (A.trace D P n).law := by
  simp only [prefixTrace,trace,Trace.supported,Trace.map,branch,Packets.execute,
    prefixBranch,PMF.map_bind,PMF.map_comp]
  rfl

theorem prefix_split (n k : ℕ) (le : k ≤ logSquaredRounds n) (z : PrefixRecord R)
    (hz : z ∈ (A.prefixTrace D P n k le).law.support) :
    z.1.1 ∈ (A.strategy.generate n).support ∧
    ∃ events, (z.1.2,events) ∈ (A.prefixBranch D P n k z.1.1).law.support ∧
      z.2 = Request.boot :: events := by
  obtain ⟨x,hx,hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  obtain ⟨s,hs,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  obtain ⟨y,hbranch,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  obtain ⟨⟨ρ,l⟩,hl,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbranch
  exact ⟨hs,l,hl,rfl⟩

theorem prefix_extension (n k : ℕ) (le : k ≤ logSquaredRounds n) (z : PrefixRecord R)
    (hz : z ∈ (A.prefixTrace D P n k le).law.support) :
    ∃ b tail, ((z.1.1,b),z.2 ++ tail) ∈ (A.trace D P n).law.support := by
  obtain ⟨hs,l,hl,eq⟩ := A.prefix_split D P n k le z hz
  unfold prefixBranch at hl
  dsimp only at hl
  obtain ⟨y,hy,tail,e⟩ := Shape.extend _ _ _ le _ hl
  have member :
      ((z.1.1,y.1),Request.boot :: y.2) ∈
        (A.prefixTrace D P n (logSquaredRounds n) le_rfl).law.support :=
    (PMF.mem_support_bind_iff _ _ _).mpr
      ⟨(z.1.1,[Request.boot]),(PMF.mem_support_map_iff _ _ _).mpr ⟨_,hs,rfl⟩,
        (PMF.mem_support_map_iff _ _ _).mpr
          ⟨((z.1.1,y.1),y.2),(PMF.mem_support_map_iff _ _ _).mpr ⟨y,hy,rfl⟩,rfl⟩⟩
  refine ⟨y.1.isSome,tail,?_⟩
  rw [← A.full_projection D P n,eq]
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨_,member,by
    simp only [acceptance,e,List.cons_append]⟩

theorem prefix_charged (n k : ℕ) (le : k ≤ logSquaredRounds n) (z : PrefixRecord R)
    (hz : z ∈ (A.prefixTrace D P n k le).law.support) :
    A.Charged n (acceptance z) ∧ z.1.1.prover.dim = 2^A.later.data n ∧
      ¬ HasWitness R z.1.1.statement ∧ ¬ Hamiltonian (D.target n z.1.1.statement).graph := by
  obtain ⟨hs,events,_,eq⟩ := A.prefix_split D P n k le z hz
  obtain ⟨_,dim,bad,graph⟩ := A.generated D n z.1.1 hs
  obtain ⟨i,hi,x,ρ,_⟩ := A.source.sample_cost A.falseOnly n _ hs
  obtain ⟨ts,h⟩ := A.chargeable n events
  refine ⟨⟨i,hi,x,ρ,ts,?_⟩,dim,bad,graph⟩
  simp only [acceptance,eq]
  exact .cons (.boot _) h

private theorem charges_append {n : ℕ} {xs ys : List Request} {ts vs : List ℕ}
    (h : List.Forall₂ (A.Charge n) xs ts) (g : List.Forall₂ (A.Charge n) ys vs) :
    List.Forall₂ (A.Charge n) (xs ++ ys) (ts ++ vs) := by
  induction h with
  | nil => exact g
  | cons p _ ih => exact .cons p ih

theorem prefix_worst (n k : ℕ) (le : k ≤ logSquaredRounds n) (z : PrefixRecord R)
    (hz : z ∈ (A.prefixTrace D P n k le).law.support) (ts : List ℕ)
    (h : List.Forall₂ (A.Charge n) z.2 ts) :
    K.graphTime D.program n z.1.1.statement + ts.sum ≤ A.budget D P n := by
  obtain ⟨b,tail,full⟩ := A.prefix_extension D P n k le z hz
  obtain ⟨vs,cost⟩ := A.chargeable n tail
  have w := A.worst_case D P n _ full (ts ++ vs) (A.charges_append h cost)
  rw [List.sum_append] at w
  exact (Nat.add_le_add_left (Nat.le_add_right _ _) _).trans w

theorem prefix_bound (p : WordAlgorithmGrowth.Poly id P.rounds) :
    ∃ c j : ℕ, ∀ n k (le : k ≤ logSquaredRounds n) z,
      z ∈ (A.prefixTrace D P n k le).law.support →
      ∀ ts, List.Forall₂ (A.Charge n) z.2 ts →
        K.graphTime D.program n z.1.1.statement + ts.sum ≤ c*(n+1)^j := by
  obtain ⟨c,j,H⟩ := A.budget_poly D P p
  exact ⟨c,j,fun n k le z hz ts h => (A.prefix_worst D P n k le z hz ts h).trans (H n)⟩

end Prover
end
end OwfCommit.CircuitFreshGraph
