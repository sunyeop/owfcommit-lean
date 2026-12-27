import OwfCommit.Circuits.Transcript.Bank
import OwfCommit.Transcripts.Encoding.Simulation

/-!
# Common paths for the logical observer and a bank of physical slots

Each sampled round has its own bounded path expansion. Construct one
expansion for the sequence, assigning each path its actual final bank
value. The input must be empty only at the slots still to be written.
There is no assumption that the physical channel is classical off those
inputs, or that it agrees with the logical channel on superpositions.
-/
namespace OwfCommit.TranscriptCircuit
open ClassicalInteraction InstrumentComposition SequentialVerifier
open TranscriptBridge
open TranscriptBuffer (Register start update Within encode Reads Processor)
open TranscriptBridge.Terminal (Agrees)
noncomputable section
set_option maxHeartbeats 580000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false

variable {ι : Type} {d m M B r : ℕ}

namespace SlotBank
variable (s : SlotBank ι M B)

def track (i : ι) : Update M := fun e a => s.put i (update B e (s.get i a)) a

theorem tracked (i : ι) (a : Fin M) (es : List Event) :
    feed (s.track i) a es = s.put i (feed (update B) (s.get i a) es) a := by
  induction es generalizing a with
  | nil => exact (s.put_get i a).symm
  | cons e es ih =>
    change feed (s.track i) (s.put i (update B e (s.get i a)) a) es =
      s.put i (feed (update B) (update B e (s.get i a)) es) a
    rw [ih,s.get_put,s.put_put]

theorem current (i : ι) (a : Fin M) (es : List Event) :
    s.get i (feed (s.track i) a es) = feed (update B) (s.get i a) es := by
  rw [s.tracked,s.get_put]

theorem unchanged {i j : ι} (ne : i ≠ j) (a : Fin M) (es : List Event) :
    s.get j (feed (s.track i) a es) = s.get j a := by
  rw [s.tracked,s.other i j _ _ ne]

def Fresh (order : List ι) (a : Fin M) : Prop :=
  ∀ i ∈ order, s.get i a = start B

theorem initial (order : List ι) : s.Fresh order s.blank := fun i _ => s.get_blank i

theorem later {i : ι} {order : List ι} {a : Fin M} (fresh : s.Fresh (i::order) a)
    (uniq : i ∉ order) (es : List Event) : s.Fresh order (feed (s.track i) a es) := by
  intro j hj
  have ne : i ≠ j := by rintro rfl; exact uniq hj
  rw [s.unchanged ne]
  exact fresh j (List.mem_cons_of_mem _ hj)

def collect (reader : Register B → List Event) (order : List ι) (a : Fin M) :=
  order.flatMap fun i => reader (s.get i a)

end SlotBank

variable (s : SlotBank ι M B) (I : ι → Family Unit d) (K : ι → Instrument Unit (d*M))

def chronological (I : ι → Family Unit d) (order : List ι) : Family Unit d :=
  fun m δ => sequence (order.map fun i => I i m δ)

/-- The path and its unnormalized output are independent of the
external statistic. Different histories may occupy the same slot value. -/
structure Expansion (order : List ι) where
  paths : Paths (chronological I order) ()
  result : Fin M → paths.Index → Fin M
  law : ∀ a, s.Fresh order a → ∀ {r} (ρ : JointOperator d r),
    (sequence (order.map K)).branch () (attach a ρ) =
      ∑ p, attach (result a p) (paths.out p ρ)
  outside : ∀ a p j, j ∉ order → s.get j (result a p) = s.get j a
  exactRead : ∀ (reader : Register B → List Event), Reads B reader →
    ∀ a, s.Fresh order a → ∀ p, s.collect reader order (result a p) = paths.events p
  size : ∀ p, (encode (paths.events p)).length ≤ order.length * B
  slots : ∀ a, s.Fresh order a → ∀ p i, i ∈ order →
    ∃ es, (encode es).length ≤ B ∧
      feed (update B) (start B) es = s.get i (result a p)

namespace Expansion
variable {s I K} {order : List ι}

def nil (s : SlotBank ι M B) (I : ι → Family Unit d) (K : ι → Instrument Unit (d*M)) :
    Expansion s I K [] where
  paths := Paths.identity d
  result a _ := a
  law a _ r ρ := by
    change (SequentialVerifier.identity (d*M)).branch () (attach a ρ) = ∑ _ : Unit, attach a ρ
    rw [identity_branch,Fintype.sum_unique]
  outside _ _ _ _ := rfl
  exactRead _ _ _ _ _ := rfl
  size _ := Nat.zero_le _
  slots _ _ _ _ h := by cases h

def cons (T : Expansion s I K order) (i : ι) (uniq : i ∉ order)
    (L : Paths (I i) ()) (fits : ∀ p, (encode (L.events p)).length ≤ B)
    (run : ∀ a, s.get i a = start B → Agrees (I i M (s.track i)) (K i) () a a) :
    Expansion s I K (i::order) where
  paths := Paths.seq L T.paths
  result a p := T.result (feed (s.track i) a (L.events p.1)) p.2
  law a fresh r ρ := by
    have first := run a (fresh i (List.mem_cons_self ..)) r ρ
    simp only [List.map_cons,SequentialVerifier.sequence,thenDo_branch]
    change _ = ∑ p : L.Index × T.paths.Index,
      attach (T.result (feed (s.track i) a (L.events p.1)) p.2) (T.paths.out p.2 (L.out p.1 ρ))
    rw [← first,L.law,branch_sum,Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun p _ => T.law _ (s.later fresh uniq (L.events p)) _
  outside a p j hj := by
    rw [List.mem_cons,not_or] at hj
    exact (T.outside _ _ _ hj.2).trans (s.unchanged (Ne.symm hj.1) _ _)
  exactRead reader ok a fresh p := by
    rcases p with ⟨x,y⟩
    let v := feed (s.track i) a (L.events x)
    change reader (s.get i (T.result v y)) ++ s.collect reader order (T.result v y) =
      L.events x ++ T.paths.events y
    rw [T.outside v y i uniq,T.exactRead reader ok v (s.later fresh uniq _) y]
    unfold v
    rw [s.current,fresh i (List.mem_cons_self ..),ok _ (fits x)]
  size p := by
    change (encode (L.events p.1 ++ T.paths.events p.2)).length ≤ _
    rw [TranscriptBuffer.encode_append,List.length_append,List.length_cons,Nat.succ_mul,
      Nat.add_comm (order.length * B)]
    exact Nat.add_le_add (fits _) (T.size _)
  slots a fresh p j hj := by
    rcases p with ⟨x,y⟩
    let v := feed (s.track i) a (L.events x)
    rcases List.mem_cons.mp hj with rfl | later
    · refine ⟨L.events x,fits x,?_⟩
      rw [T.outside _ _ _ uniq,s.current,fresh _ (List.mem_cons_self ..)]
    · exact T.slots v (s.later fresh uniq _) y j later

variable (T : Expansion s I K order)

include T in
theorem replay {reader : Register B → List Event} (ok : Reads B reader)
    (a : Fin M) (fresh : s.Fresh order a) (δ : Update m) (b : Fin m) (ρ : JointOperator d r) :
    let σ := (sequence (order.map K)).branch () (attach a ρ)
    (chronological I order m δ).branch () (attach b ρ) =
      ∑ c : Fin M, attach (feed δ b (s.collect reader order c)) (sector c c σ) := by
  intro σ
  dsimp only [σ]
  rw [T.paths.law,T.law a fresh]
  simp_rw [sector_sum,attach_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_eq_single_of_mem (T.result a p) (Finset.mem_univ _)]
  · simp [sector_attach,T.exactRead reader ok a fresh p]
  · intro c _ ne
    rw [sector_attach,ite_eq_right (fun h => ne h.1)]
    simp [attach]

theorem occupied (a : Fin M) (fresh : s.Fresh order a) (ρ : JointOperator d r)
    (c : Fin M) (nz : sector c c ((sequence (order.map K)).branch () (attach a ρ)) ≠ 0) :
    ∃ p, T.result a p = c := by
  by_contra! none
  apply nz
  rw [T.law a fresh,sector_sum]
  apply Finset.sum_eq_zero
  intro p _
  rw [sector_attach,ite_eq_right (fun h => none p h.1.symm)]

end Expansion

theorem expand (each : ∀ i, Within (I i) () B)
    (run : ∀ i a, s.get i a = start B → Agrees (I i M (s.track i)) (K i) () a a)
    (order : List ι) (uniq : order.Nodup) : Nonempty (Expansion s I K order) := by
  induction order with
  | nil => exact ⟨Expansion.nil s I K⟩
  | cons i order ih =>
    obtain ⟨head,tail⟩ := List.nodup_cons.mp uniq
    obtain ⟨T⟩ := ih tail
    obtain ⟨L,fits⟩ := each i
    exact ⟨T.cons i head L fits (run i)⟩

end
end OwfCommit.TranscriptCircuit
