import V19GuessProofDomain
import V19GuessProofPrefix
import V19GuessProofTerminal

/-! A post-mask reply, the entire remaining exchange, and the terminal share challenge at a fixed receiver tape. -/
namespace OwfCommit.V19GuessProofRoot

open ClassicalInteraction Matrix NativeSenderOpening
open V19FlowProofPlan (Plan eval Bounded)
open V19ResponderProofLocal (constant bind eval_bind eval_constant eval_map bounded_constant bounded_bind bounded_map)
open V19UniformSender (memory width interpreter)
open V19SendProofPlan (send send_bounded)
open V19NativeTrial (BornRead)
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 2200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CompilerTarget TwoPhaseCommitment
open V19GuessProofBody (Body Clean cost)
open V19GuessProofTerminal (Good terminal)
open V19GuessProofPrefix (Place span)
open V19GuessProofDomain (Lands continueAt)
open V19GuessProofPaths (yes)
open V19GuessEffect (terminalRead acceptanceEffectAtTape)
open private OwfCommit.V19NativeTrial.outcomeEffect from V19NativeTrial

variable (S : Schedule) (R : PublicStop.Rule) (A : V19UniformSender.Program) (n k : ℕ)
    (negate : Bool) (normal : S.normal n = true)
    (component : Fin (S.componentsPred n+1)) (i : Fin (S.copies.count n))

local notation "P₀" => R.protocol S.copies.protocol
local notation "C₀" => interpreter.circuit P₀ A n
local notation "tailStart" => V19PreKeyExecution.boundary S n i + 1

def remaining := (P₀).rounds n - tailStart

variable (D : Transcript → Message → Body (width A n)) (tape : Bits ((R.protocol S.copies.protocol).receiverCoins n))
    (t : Transcript) (m c : Message)

def start : Place :=
  let next := t ++ [(m,(P₀).reply n tape t m)]
  if R.valid n next then some (next,c) else none

def path : Plan Place (memory A n) k :=
  span P₀ A n k (R.valid n) tape tailStart (start S R n tape t m c) (remaining S R n i)

def last (measure : Bool) : Place → Plan Bool (memory A n) k
  | none => constant false
  | some (u,z) => terminal A n k u z (D u z) negate measure

def trial (measure : Bool) : Plan Bool (memory A n) k :=
  bind (path S R A n k i tape t m c) (remaining S R n i) (last A n k negate D measure)

structure Safe : Prop where
  budget : A.gates.fuel n ≤ k
  good : ∀ u z, Lands (path S R A n k i tape t m c) (remaining S R n i) (some (u,z)) →
    Clean (D u z) ∧ cost (D u z) ≤ k ∧ Good S R A n component u z (D u z)

variable (safe : Safe S R A n k component i D tape t m c)

include safe in
theorem bounded (measure : Bool) :
    Bounded (trial S R A n k negate i D tape t m c measure) (remaining S R n i + 5) := by
  unfold trial
  apply V19GuessProofDomain.bound _
    (V19GuessProofPrefix.prefix_bound P₀ A n k (R.valid n) tape safe.budget _ _ _)
  rintro (_ | ⟨u,z⟩) landed
  · exact bounded_constant 5 false
  · obtain ⟨clean,size,_⟩ := safe.good u z landed
    exact V19GuessProofTerminal.bounded A n k u z (D u z) safe.budget size clean negate measure

include safe in
theorem legal (measure : Bool) :
    eval (trial S R A n k negate i D tape t m c measure) (remaining S R n i + 5) [] yes =
      acceptanceEffectAtTape (C := C₀) S n R negate normal component i tape t m c measure := by
  let B := terminalRead (C := C₀) S n R negate normal component measure
  let E := V19GuessProofPrefix.value P₀ A n tape false B true
  let M := path S R A n k i tape t m c
  have ok : ∀ a, Lands M (remaining S R n i) a →
      eval (last A n k negate D measure a) 5 [] yes = E a := by
    rintro (_ | ⟨u,z⟩) landed
    · rw [last,eval_constant]
      simp [E,V19GuessProofPrefix.value,OwfCommit.V19NativeTrial.outcomeEffect,yes]
    · obtain ⟨_,size,H⟩ := safe.good u z landed
      exact V19GuessProofTerminal.legal S R A n k component u z (D u z) safe.budget size
        normal H tape negate measure
  rw [trial,continueAt M ok]
  unfold M E path
  rw [V19GuessProofPrefix.effect P₀ A n k (R.valid n) tape safe.budget]
  let next := t ++ [(m,(P₀).reply n tape t m)]
  by_cases h : R.valid n next = true
  · dsimp only [next] at h
    simp only [start,acceptanceEffectAtTape,ite_eq_left h]
    rfl
  · dsimp only [next] at h
    simp [start,acceptanceEffectAtTape,h,V19GuessProofPrefix.value,OwfCommit.V19NativeTrial.outcomeEffect]

end
end OwfCommit.V19GuessProofRoot
