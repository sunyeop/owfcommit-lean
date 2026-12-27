import OwfCommit.Circuits.Transcript.ActionWire

/-!
# Comparing continuations only at the attached label

Different devices may use different bounds for the same public reply.
First group their branches by the raw message or abort. If the message
appears on one side only, its measured operator vanishes. The next
instruments need to agree only on inputs with the current label.
-/
namespace OwfCommit.TranscriptCircuit.Wire

open ClassicalInteraction InstrumentComposition
open CircuitAlphabet (erase)
open CircuitContinuation.Watch (branchAt Packet)
open TranscriptBridge (attach attach_sum monitor monitor_attach)
open TranscriptBridge.Terminal (Agrees)
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 2600

open private OwfCommit.CircuitContinuation.extendReply
  OwfCommit.CircuitContinuation.extend_zero
  OwfCommit.CircuitContinuation.extend_left from OwfCommit.Circuits.Interactions.ContinuationReply
open private OwfCommit.CircuitContinuation.Watch.sum_raw from OwfCommit.Circuits.Interactions.ContinuationWatchReply

variable {d m r : ℕ} {Ω : Type} [Fintype Ω] {u v : Finset Message}

private theorem outside (I : Instrument (Packet u) d) (ρ : JointOperator d r)
    (x : Option Message) (absent : ¬ ∃ i : Packet u, erase i = x) :
    branchAt I x ρ = 0 := by
  have h (i : Packet u) : erase i ≠ x := fun e => absent ⟨i,e⟩
  simp [branchAt,h]

theorem quiet (I : Instrument (Packet u) d)
    (a : Fin m) (ρ : JointOperator d r) (x : Option Message) :
    branchAt (monitor (fun _ => id) I) x (attach a ρ) =
      attach a (branchAt I x ρ) := by
  unfold branchAt
  rw [attach_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [monitor_attach]
  by_cases h : erase i = x <;> simp [h,attach]

theorem bind (I : Instrument (Packet u) d) (J : Instrument (Packet v) (d*m))
    (K : Packet u → Instrument Ω (d*m)) (L : Packet v → Instrument Ω (d*m))
    (z : Ω) (a : Fin m)
    (same : ∀ {r} (ρ : JointOperator d r) x,
      branchAt J x (attach a ρ) = attach a (branchAt I x ρ))
    (next : ∀ x y, erase x = erase y → Agrees (K x) (L y) z a a) :
    Agrees (thenBranch (monitor (fun _ => id) I) K) (thenBranch J L) z a a := by
  intro r ρ
  let U := Finset.univ.image (erase (m := u)) ∪ Finset.univ.image (erase (m := v))
  let f := OwfCommit.CircuitContinuation.extendReply (r := r) K L z
  let g := OwfCommit.CircuitContinuation.extendReply (r := r) L K z
  have f0 : ∀ x, f x 0 = 0 := OwfCommit.CircuitContinuation.extend_zero K L z
  have g0 : ∀ x, g x 0 = 0 := OwfCommit.CircuitContinuation.extend_zero L K z
  have fx : ∀ i σ, f (erase i) σ = (K i).branch z σ :=
    OwfCommit.CircuitContinuation.extend_left K L z
  have gx : ∀ i σ, g (erase i) σ = (L i).branch z σ :=
    OwfCommit.CircuitContinuation.extend_left L K z
  rw [OwfCommit.CircuitContinuation.Watch.sum_raw _ K z _ U Finset.subset_union_left f f0 fx,
      OwfCommit.CircuitContinuation.Watch.sum_raw J L z _ U Finset.subset_union_right g g0 gx]
  apply Finset.sum_congr rfl
  intro x _
  have e := (quiet I a ρ x).trans (same ρ x).symm
  by_cases hu : ∃ i : Packet u, erase i = x
  · by_cases hv : ∃ j : Packet v, erase j = x
    · obtain ⟨i,hi⟩ := hu
      obtain ⟨j,hj⟩ := hv
      rw [quiet,same]
      have ai : ∀ σ, f x σ = (K i).branch z σ := hi ▸ fx i
      have bj : ∀ σ, g x σ = (L j).branch z σ := hj ▸ gx j
      rw [ai,bj]
      exact next i j (hi.trans hj.symm) r _
    · rw [e,outside J _ x hv,f0,g0]
  · rw [← e,outside _ _ x hu,f0,g0]

end
end OwfCommit.TranscriptCircuit.Wire
